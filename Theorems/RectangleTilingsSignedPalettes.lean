import Theorems.RectangleTilingsCoreRodPalettes

/-!
# Signed compact moves and protected core/rod palettes

Both directions of relocation retain the original endpoint runs.  The
geometric palette allows a different side of the local plane in each free
coordinate; the long run coordinate of a rod is never constrained or moved.
-/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

open scoped BigOperators Classical

/-- One physical move, retaining its nonnegative sweep and direction. -/
structure SignedCompactMove (d : ℕ) where
  base : HalfOpenLatticeBox d
  axis : Fin d
  distance : ℕ
  forward : Bool

def SignedCompactMove.source {d : ℕ} (S : SignedCompactMove d) : HalfOpenLatticeBox d :=
  if S.forward then S.base else S.base.translate (Pi.single S.axis (S.distance : ℤ))

def SignedCompactMove.target {d : ℕ} (S : SignedCompactMove d) : HalfOpenLatticeBox d :=
  if S.forward then S.base.translate (Pi.single S.axis (S.distance : ℤ)) else S.base

def SignedCompactMove.hull {d : ℕ} (S : SignedCompactMove d) : HalfOpenLatticeBox d :=
  compactRelocationHull S.base S.axis S.distance

def SignedCompactMove.endpointRun {d : ℕ} (S : SignedCompactMove d) (upper : Bool) :
    HalfOpenLatticeBox d :=
  compactRelocationRun S.base S.axis S.distance upper

/-- The signed correction is still given by two literal physical runs. -/
def SignedCompactMove.correction {d nearFactor gap : ℕ}
    (S : SignedCompactMove d) (F : RegulatedFaceFamily d nearFactor gap)
    (x : FreeBinaryShift d) (P : Finset (Box d)) (H : HalfOpenLatticeBox d) : RectangleChargeRing P :=
  let lower := actualCarrierVector F x P (runGeometryCells (S.endpointRun false)) H
  let upper := actualCarrierVector F x P (runGeometryCells (S.endpointRun true)) H
  if S.forward then lower - upper else upper - lower

theorem SignedCompactMove.exact_owner_vector {d nearFactor gap : ℕ}
    (S : SignedCompactMove d) (F : RegulatedFaceFamily d nearFactor gap)
    (x : FreeBinaryShift d) (P : Finset (Box d))
    (hB : ∀ j, S.base.lower j ≤ S.base.upper j) (H : HalfOpenLatticeBox d) :
    actualCarrierVector F x P (runGeometryCells S.target) H + S.correction F x P H =
      actualCarrierVector F x P (runGeometryCells S.source) H := by
  have h := compactRelocation_exact_owner_vector F x P S.base S.axis S.distance (hB S.axis) H
  cases hf : S.forward <;>
    simp only [SignedCompactMove.source, SignedCompactMove.target, SignedCompactMove.correction,
      SignedCompactMove.endpointRun, hf, Bool.false_eq_true, if_false, if_true]
  · linear_combination -h
  · linear_combination h

theorem SignedCompactMove.hull_nested {d : ℕ} (S : SignedCompactMove d)
    (stratum : HalfOpenLatticeBox d) (hs : S.source.IsNestedIn stratum)
    (ht : S.target.IsNestedIn stratum) : S.hull.IsNestedIn stratum := by
  have hb : S.base.IsNestedIn stratum := by
    cases hf : S.forward
    · simpa [SignedCompactMove.target, hf] using ht
    · simpa [SignedCompactMove.source, hf] using hs
  have hm : (S.base.translate (Pi.single S.axis (S.distance : ℤ))).IsNestedIn stratum := by
    cases hf : S.forward
    · simpa [SignedCompactMove.source, hf] using hs
    · simpa [SignedCompactMove.target, hf] using ht
  intro j
  by_cases hj : j = S.axis
  · subst j
    have h₀ := hb S.axis
    have h₁ := hm S.axis
    simp only [HalfOpenLatticeBox.translate, Pi.add_apply, Pi.single_eq_same] at h₁
    simp only [SignedCompactMove.hull, compactRelocationHull, HalfOpenLatticeBox.axisSlab,
      Function.update_self]
    exact ⟨h₀.1, by omega, by omega⟩
  · simpa only [SignedCompactMove.hull, compactRelocationHull, HalfOpenLatticeBox.axisSlab,
      Function.update_of_ne hj] using hb j

theorem SignedCompactMove.endpointRun_nested {d : ℕ} (S : SignedCompactMove d)
    (stratum : HalfOpenLatticeBox d) (hs : S.source.IsNestedIn stratum)
    (ht : S.target.IsNestedIn stratum) (upper : Bool) :
    (S.endpointRun upper).IsNestedIn stratum := by
  have hb : ∀ j, S.base.lower j ≤ S.base.upper j := by
    cases hf : S.forward
    · have h : S.base.IsNestedIn stratum := by simpa [SignedCompactMove.target, hf] using ht
      exact fun j => (h j).2.1
    · have h : S.base.IsNestedIn stratum := by simpa [SignedCompactMove.source, hf] using hs
      exact fun j => (h j).2.1
  have hn := compactRelocationRun_nested_hull S.base S.axis S.distance upper hb
  have hh := S.hull_nested stratum hs ht
  intro j
  exact ⟨(hh j).1.trans (hn j).1, (hn j).2.1, (hn j).2.2.trans (hh j).2.2⟩

/-- Every integer displacement has a physical signed move with its literal
absolute length.  A negative displacement uses the final box as the sweep base. -/
theorem exists_signedCompactMove {d : ℕ} (B : HalfOpenLatticeBox d) (i : Fin d) (z : ℤ) :
    ∃ S : SignedCompactMove d, S.axis = i ∧ S.distance = z.natAbs ∧
      S.source = B ∧ S.target = B.translate (Pi.single i z) := by
  by_cases hz : 0 ≤ z
  · let S : SignedCompactMove d := ⟨B, i, z.natAbs, true⟩
    have ha : (z.natAbs : ℤ) = z := by simp [abs_of_nonneg hz]
    refine ⟨S, rfl, rfl, rfl, ?_⟩
    simp only [S, SignedCompactMove.target, if_true, ha]
  · let S : SignedCompactMove d := ⟨B.translate (Pi.single i z), i, z.natAbs, false⟩
    have ha : (z.natAbs : ℤ) = -z := by
      simp [abs_of_neg (lt_of_not_ge hz)]
    refine ⟨S, rfl, rfl, ?_, rfl⟩
    apply HalfOpenLatticeBox.ext <;> funext j <;> by_cases hj : j = i
    all_goals first
      | subst j; simp [S, SignedCompactMove.source, HalfOpenLatticeBox.translate, ha]
      | simp [S, SignedCompactMove.source, HalfOpenLatticeBox.translate, ha, hj]

def signedCompactPaletteStage {d : ℕ} (B : HalfOpenLatticeBox d) (z : Site d)
    (k : ℕ) : HalfOpenLatticeBox d :=
  B.translate (fun j => if j.val < k then z j else 0)

theorem signedCompactPaletteStage_zero {d : ℕ} (B : HalfOpenLatticeBox d) (z : Site d) :
    signedCompactPaletteStage B z 0 = B := by
  apply HalfOpenLatticeBox.ext <;> funext j <;>
    simp [signedCompactPaletteStage, HalfOpenLatticeBox.translate]

theorem signedCompactPaletteStage_last {d : ℕ} (B : HalfOpenLatticeBox d) (z : Site d) :
    signedCompactPaletteStage B z d = B.translate z := by
  apply HalfOpenLatticeBox.ext <;> funext j <;>
    simp [signedCompactPaletteStage, HalfOpenLatticeBox.translate]

theorem signedCompactPaletteStage_step {d : ℕ} (B : HalfOpenLatticeBox d) (z : Site d)
    (i : Fin d) :
    signedCompactPaletteStage B z (i.val + 1) =
      (signedCompactPaletteStage B z i.val).translate (Pi.single i (z i)) := by
  apply HalfOpenLatticeBox.ext <;> funext j <;> by_cases hji : j = i
  all_goals first
    | subst j; simp [signedCompactPaletteStage, HalfOpenLatticeBox.translate]
    | have hval : j.val ≠ i.val := fun h => hji (Fin.ext h)
      simp only [signedCompactPaletteStage, HalfOpenLatticeBox.translate, Pi.add_apply,
        Pi.single_eq_of_ne hji, zero_add]
      by_cases hj : j.val < i.val
      · simp only [if_pos hj, if_pos (show j.val < i.val + 1 by omega)]
      · simp only [if_neg hj, if_neg (show ¬ j.val < i.val + 1 by omega)]

theorem signedCompactPaletteStage_nested {d : ℕ} (B stratum : HalfOpenLatticeBox d)
    (z : Site d) (hB : B.IsNestedIn stratum) (hLast : (B.translate z).IsNestedIn stratum)
    (k : ℕ) : (signedCompactPaletteStage B z k).IsNestedIn stratum := by
  intro j
  by_cases hj : j.val < k
  · simpa only [signedCompactPaletteStage, HalfOpenLatticeBox.translate, Pi.add_apply,
      if_pos hj] using hLast j
  · simpa only [signedCompactPaletteStage, HalfOpenLatticeBox.translate, Pi.add_apply,
      if_neg hj, zero_add] using hB j

/-- The output carries actual signed moves, not just a final placement. -/
theorem exists_signedCompactPaletteChain {d : ℕ} (B stratum : HalfOpenLatticeBox d)
    (z : Site d) (hB : B.IsNestedIn stratum) (hLast : (B.translate z).IsNestedIn stratum) :
    ∃ move : Fin d → SignedCompactMove d,
      (∀ i, (move i).axis = i ∧ (move i).distance = (z i).natAbs ∧
        (move i).source = signedCompactPaletteStage B z i.val ∧
        (move i).target = signedCompactPaletteStage B z (i.val + 1)) ∧
      (∀ i, (move i).hull.IsNestedIn stratum ∧
        ∀ upper, ((move i).endpointRun upper).IsNestedIn stratum) := by
  have hex (i : Fin d) := exists_signedCompactMove (signedCompactPaletteStage B z i.val) i (z i)
  choose move ha hd hs ht using hex
  have htarget (i : Fin d) : (move i).target = signedCompactPaletteStage B z (i.val + 1) :=
    (ht i).trans (signedCompactPaletteStage_step B z i).symm
  refine ⟨move, fun i => ⟨ha i, hd i, hs i, htarget i⟩, ?_⟩
  intro i
  have hsource : (move i).source.IsNestedIn stratum :=
    (hs i).symm ▸ signedCompactPaletteStage_nested B stratum z hB hLast i.val
  have hdest : (move i).target.IsNestedIn stratum :=
    (htarget i).symm ▸ signedCompactPaletteStage_nested B stratum z hB hLast (i.val + 1)
  exact ⟨(move i).hull_nested stratum hsource hdest,
    fun upper => (move i).endpointRun_nested stratum hsource hdest upper⟩

theorem signedCompactPaletteChain_exact_owner_vector {d nearFactor gap : ℕ}
    (F : RegulatedFaceFamily d nearFactor gap) (x : FreeBinaryShift d) (P : Finset (Box d))
    (B stratum : HalfOpenLatticeBox d) (z : Site d) (hB : B.IsNestedIn stratum)
    (hLast : (B.translate z).IsNestedIn stratum) (move : Fin d → SignedCompactMove d)
    (hs : ∀ i, (move i).source = signedCompactPaletteStage B z i.val)
    (ht : ∀ i, (move i).target = signedCompactPaletteStage B z (i.val + 1))
    (H : HalfOpenLatticeBox d) :
    actualCarrierVector F x P (runGeometryCells (B.translate z)) H +
      (∑ i : Fin d, (move i).correction F x P H) =
        actualCarrierVector F x P (runGeometryCells B) H := by
  let Q (k : ℕ) := actualCarrierVector F x P (runGeometryCells (signedCompactPaletteStage B z k)) H
  have hc (i : Fin d) : (move i).correction F x P H = Q i.val - Q (i.val + 1) := by
    have hn : (move i).base.IsNestedIn stratum := by
      cases hf : (move i).forward
      · have h : (move i).target.IsNestedIn stratum :=
          (ht i).symm ▸ signedCompactPaletteStage_nested B stratum z hB hLast (i.val + 1)
        simpa [SignedCompactMove.target, hf] using h
      · have h : (move i).source.IsNestedIn stratum :=
          (hs i).symm ▸ signedCompactPaletteStage_nested B stratum z hB hLast i.val
        simpa [SignedCompactMove.source, hf] using h
    have h := (move i).exact_owner_vector F x P (fun j => (hn j).2.1) H
    rw [hs i, ht i] at h
    change Q (i.val + 1) + (move i).correction F x P H = Q i.val at h
    exact eq_sub_of_add_eq' h
  simp_rw [hc]
  have hsum : (∑ i : Fin d, (Q i.val - Q (i.val + 1))) = Q 0 - Q d := by
    simpa only [Finset.sum_range_sub'] using
      (Fin.sum_univ_eq_sum_range (fun k : ℕ => Q k - Q (k + 1)) d)
  rw [hsum]
  simp only [Q, signedCompactPaletteStage_zero, signedCompactPaletteStage_last]
  abel

/-- Unlike a one-sided sweep, residue-correct placement works in either
direction.  The endpoint room is the only geometric capacity assumption. -/
theorem exists_signedCompactPalettePlacement {d : ℕ} (M : ℕ) (hM : 0 < M)
    (B stratum : HalfOpenLatticeBox d) (cuts : Finset (Fin d)) (hB : B.IsNestedIn stratum)
    (origin : Site d) (pitch clearance : ℤ) (slot : ℕ) (hClearance : 0 ≤ clearance)
    (hWidth : ∀ i ∉ cuts, B.upper i - B.lower i + (M : ℤ) + clearance ≤ pitch)
    (hLower : ∀ i ∉ cuts, stratum.lower i + clearance ≤ origin i + (slot : ℤ) * pitch)
    (hUpper : ∀ i ∉ cuts, origin i + ((slot : ℤ) + 1) * pitch ≤ stratum.upper i) :
    ∃ z : Site d, (∀ i ∈ cuts, z i = 0) ∧ (∀ i, (M : ℤ) ∣ z i) ∧
      (B.translate z).IsNestedIn stratum ∧
      (∀ i ∉ cuts, (B.translate z).lower i = residueLaneStart M (origin i) pitch (B.lower i) slot ∧
        origin i + (slot : ℤ) * pitch ≤ (B.translate z).lower i ∧
        (B.translate z).upper i + clearance ≤ origin i + ((slot : ℤ) + 1) * pitch) ∧
      ∃ move : Fin d → SignedCompactMove d,
        (∀ i, (move i).axis = i ∧ (move i).distance = (z i).natAbs ∧
          (move i).source = signedCompactPaletteStage B z i.val ∧
          (move i).target = signedCompactPaletteStage B z (i.val + 1)) ∧
        (∀ i, (move i).hull.IsNestedIn stratum ∧
          ∀ upper, ((move i).endpointRun upper).IsNestedIn stratum) := by
  let z : Site d := fun i => if i ∈ cuts then 0 else
    residueLaneStart M (origin i) pitch (B.lower i) slot - B.lower i
  have hcut (i : Fin d) (hi : i ∈ cuts) : z i = 0 := by simp [z, hi]
  have hfree (i : Fin d) (hi : i ∉ cuts) :
      (B.translate z).lower i = residueLaneStart M (origin i) pitch (B.lower i) slot ∧
        origin i + (slot : ℤ) * pitch ≤ (B.translate z).lower i ∧
        (B.translate z).upper i + clearance ≤ origin i + ((slot : ℤ) + 1) * pitch := by
    have h := residueLaneStart_spec M hM (origin i) pitch (B.lower i) slot
    have hw := hWidth i hi
    simp only [HalfOpenLatticeBox.translate, Pi.add_apply, z, if_neg hi]
    rw [add_mul, one_mul]
    exact ⟨by omega, by omega, by omega⟩
  have hdiv (i : Fin d) : (M : ℤ) ∣ z i := by
    by_cases hi : i ∈ cuts
    · simp [hcut i hi]
    · have h := (residueLaneStart_spec M hM (origin i) pitch (B.lower i) slot).2.2.symm.dvd
      simpa [z, hi] using h
  have hn : (B.translate z).IsNestedIn stratum := by
    intro i
    by_cases hi : i ∈ cuts
    · simpa only [HalfOpenLatticeBox.translate, Pi.add_apply, hcut i hi, zero_add] using hB i
    · have hf := hfree i hi
      have hl := hLower i hi
      have hu := hUpper i hi
      have hw := (hB i).2.1
      change stratum.lower i ≤ z i + B.lower i ∧ z i + B.lower i ≤ z i + B.upper i ∧
        z i + B.upper i ≤ stratum.upper i
      simp only [HalfOpenLatticeBox.translate, Pi.add_apply] at hf
      exact ⟨by omega, by omega, by omega⟩
  exact ⟨z, hcut, hdiv, hn, hfree, exists_signedCompactPaletteChain B stratum z hB hn⟩

theorem signedCompactPalettePlacement_tiling {d : ℕ} {P : Finset (Box d)}
    (B : HalfOpenLatticeBox d) (z : Site d) (h : FiniteRegionTiling P (runGeometryCells B)) :
    FiniteRegionTiling P (runGeometryCells (B.translate z)) := by
  rw [runGeometryCells_translate_image]
  exact h.translate_image z

end ContinuousRectangleTilings
