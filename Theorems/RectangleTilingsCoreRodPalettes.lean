import Theorems.RectangleTilingsCompactPacketReduction
import Theorems.RectangleTilingsCompactRelocation
import Theorems.RectangleTilingsTaggedRunOverlay

/-!
# Literal multi-coordinate compact relocation and private palettes

The intermediate sweep boxes and both endpoint runs are retained.  In
particular, relocating in several free coordinates does not silently discard
the corrections from an earlier coordinate.
-/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

open scoped BigOperators Classical

/-- Perform the first `k` of the prescribed nonnegative coordinate moves. -/
def compactPaletteStage {d : ℕ} (B : HalfOpenLatticeBox d) (D : Fin d → ℕ)
    (k : ℕ) : HalfOpenLatticeBox d :=
  B.translate (fun j => if j.val < k then (D j : ℤ) else 0)

theorem compactPaletteStage_zero {d : ℕ} (B : HalfOpenLatticeBox d) (D : Fin d → ℕ) :
    compactPaletteStage B D 0 = B := by
  apply HalfOpenLatticeBox.ext <;> funext j <;>
    simp [compactPaletteStage, HalfOpenLatticeBox.translate]

theorem compactPaletteStage_last {d : ℕ} (B : HalfOpenLatticeBox d) (D : Fin d → ℕ) :
    compactPaletteStage B D d = B.translate (fun j => (D j : ℤ)) := by
  apply HalfOpenLatticeBox.ext <;> funext j <;>
    simp [compactPaletteStage, HalfOpenLatticeBox.translate]

theorem compactPaletteStage_step {d : ℕ} (B : HalfOpenLatticeBox d) (D : Fin d → ℕ)
    (i : Fin d) :
    compactPaletteStage B D (i.val + 1) =
      (compactPaletteStage B D i.val).translate (Pi.single i (D i : ℤ)) := by
  apply HalfOpenLatticeBox.ext <;> funext j <;> by_cases hji : j = i
  all_goals first
    | subst j; simp [compactPaletteStage, HalfOpenLatticeBox.translate]
    | have hval : j.val ≠ i.val := fun h => hji (Fin.ext h)
      simp only [compactPaletteStage, HalfOpenLatticeBox.translate, Pi.add_apply,
        Pi.single_eq_of_ne hji, zero_add]
      by_cases hj : j.val < i.val
      · simp only [if_pos hj, if_pos (show j.val < i.val + 1 by omega)]
      · simp only [if_neg hj, if_neg (show ¬ j.val < i.val + 1 by omega)]

theorem compactPaletteStage_width {d : ℕ} (B : HalfOpenLatticeBox d)
    (D : Fin d → ℕ) (k : ℕ) (j : Fin d) :
    (compactPaletteStage B D k).upper j - (compactPaletteStage B D k).lower j =
      B.upper j - B.lower j := by
  simp only [compactPaletteStage, HalfOpenLatticeBox.translate, Pi.add_apply]
  ring

/-- Every intermediate box and the full sweep stay in the original stratum. -/
theorem compactPaletteStage_nested {d : ℕ} (B stratum : HalfOpenLatticeBox d)
    (D : Fin d → ℕ) (hB : B.IsNestedIn stratum)
    (hLast : (B.translate (fun j => (D j : ℤ))).IsNestedIn stratum) (k : ℕ) :
    (compactPaletteStage B D k).IsNestedIn stratum := by
  intro j
  by_cases hj : j.val < k
  · simpa only [compactPaletteStage, HalfOpenLatticeBox.translate, Pi.add_apply, if_pos hj] using hLast j
  · simpa only [compactPaletteStage, HalfOpenLatticeBox.translate, Pi.add_apply, if_neg hj, zero_add] using hB j

theorem compactPaletteSweep_nested {d : ℕ} (B stratum : HalfOpenLatticeBox d)
    (D : Fin d → ℕ) (hB : B.IsNestedIn stratum)
    (hLast : (B.translate (fun j => (D j : ℤ))).IsNestedIn stratum) (i : Fin d) :
    (compactRelocationHull (compactPaletteStage B D i.val) i (D i)).IsNestedIn stratum := by
  intro j
  have hOld := compactPaletteStage_nested B stratum D hB hLast i.val j
  have hNew := compactPaletteStage_nested B stratum D hB hLast (i.val + 1) j
  rw [compactPaletteStage_step] at hNew
  by_cases hji : j = i
  · subst j
    simp only [compactRelocationHull, HalfOpenLatticeBox.axisSlab, Function.update_self]
    simp only [HalfOpenLatticeBox.translate, Pi.add_apply, Pi.single_eq_same] at hNew
    exact ⟨hOld.1, by have h := hOld.2.1; omega, by omega⟩
  · simpa only [compactRelocationHull, HalfOpenLatticeBox.axisSlab,
      Function.update_of_ne hji] using hOld

/-- The literal endpoint runs for the successive coordinate moves. -/
def compactPaletteCorrection {d : ℕ} (B : HalfOpenLatticeBox d) (D : Fin d → ℕ)
    (i : Fin d) (upper : Bool) : HalfOpenLatticeBox d :=
  compactRelocationRun (compactPaletteStage B D i.val) i (D i) upper

theorem compactPaletteCorrection_interval {d : ℕ} (B : HalfOpenLatticeBox d)
    (D : Fin d → ℕ) (i : Fin d) (upper : Bool) :
    let start := if upper then B.upper i else B.lower i
    (compactPaletteCorrection B D i upper).lower i = start ∧
      (compactPaletteCorrection B D i upper).upper i = start + (D i : ℤ) := by
  simpa [compactPaletteCorrection, compactPaletteStage, HalfOpenLatticeBox.translate] using
    compactRelocationRun_endpoints (compactPaletteStage B D i.val) i (D i) upper

theorem compactPaletteCorrection_nested {d : ℕ} (B stratum : HalfOpenLatticeBox d)
    (D : Fin d → ℕ) (hB : B.IsNestedIn stratum)
    (hLast : (B.translate (fun j => (D j : ℤ))).IsNestedIn stratum)
    (i : Fin d) (upper : Bool) :
    (compactPaletteCorrection B D i upper).IsNestedIn stratum := by
  have hstage := compactPaletteStage_nested B stratum D hB hLast i.val
  have hrun := compactRelocationRun_nested_hull (compactPaletteStage B D i.val) i (D i)
    upper (fun j => (hstage j).2.1)
  have hsweep := compactPaletteSweep_nested B stratum D hB hLast i
  intro j
  exact ⟨(hsweep j).1.trans (hrun j).1, (hrun j).2.1,
    (hrun j).2.2.trans (hsweep j).2.2⟩

/-- Exact full incidence-vector conservation, including every literal correction. -/
theorem compactPalette_exact_owner_vector {d nearFactor gap : ℕ}
    (F : RegulatedFaceFamily d nearFactor gap) (x : FreeBinaryShift d) (P : Finset (Box d))
    (B : HalfOpenLatticeBox d) (D : Fin d → ℕ) (hB : ∀ j, B.lower j ≤ B.upper j)
    (owner : HalfOpenLatticeBox d) :
    actualCarrierVector F x P (runGeometryCells (B.translate (fun j => (D j : ℤ)))) owner +
      (∑ i : Fin d,
        (actualCarrierVector F x P (runGeometryCells (compactPaletteCorrection B D i false)) owner -
          actualCarrierVector F x P (runGeometryCells (compactPaletteCorrection B D i true)) owner)) =
      actualCarrierVector F x P (runGeometryCells B) owner := by
  let Q (k : ℕ) := actualCarrierVector F x P (runGeometryCells (compactPaletteStage B D k)) owner
  have hc (i : Fin d) :
      actualCarrierVector F x P (runGeometryCells (compactPaletteCorrection B D i false)) owner -
        actualCarrierVector F x P (runGeometryCells (compactPaletteCorrection B D i true)) owner =
          Q i.val - Q (i.val + 1) := by
    have hb : (compactPaletteStage B D i.val).lower i ≤
        (compactPaletteStage B D i.val).upper i := by
      simpa [compactPaletteStage, HalfOpenLatticeBox.translate] using hB i
    have h := compactRelocation_exact_owner_vector F x P (compactPaletteStage B D i.val)
      i (D i) hb owner
    rw [← compactPaletteStage_step] at h
    change Q (i.val + 1) +
      actualCarrierVector F x P (runGeometryCells (compactPaletteCorrection B D i false)) owner -
        actualCarrierVector F x P (runGeometryCells (compactPaletteCorrection B D i true)) owner =
          Q i.val at h
    linear_combination h
  simp_rw [hc]
  have hs : (∑ i : Fin d, (Q i.val - Q (i.val + 1))) = Q 0 - Q d := by
    simpa only [Finset.sum_range_sub'] using
      (Fin.sum_univ_eq_sum_range (fun k : ℕ => Q k - Q (k + 1)) d)
  rw [hs]
  change actualCarrierVector F x P (runGeometryCells (B.translate (fun j => (D j : ℤ)))) owner +
    (Q 0 - Q d) = _
  simp only [Q, compactPaletteStage_zero, compactPaletteStage_last]
  abel

/-- Simultaneous private residue slots in all free coordinates.  The supplied
stratum is an ordinary geometric box; no placement certificate is assumed. -/
theorem exists_compactPalettePlacement {d : ℕ} (M : ℕ) (hM : 0 < M)
    (B stratum : HalfOpenLatticeBox d) (cuts : Finset (Fin d)) (hB : B.IsNestedIn stratum)
    (origin : Site d) (pitch clearance : ℤ) (slot : ℕ) (hClearance : 0 ≤ clearance)
    (hAfter : ∀ i ∉ cuts, B.lower i < origin i + (slot : ℤ) * pitch)
    (hWidth : ∀ i ∉ cuts, B.upper i - B.lower i + (M : ℤ) + clearance ≤ pitch)
    (hLower : ∀ i ∉ cuts, stratum.lower i + clearance ≤ origin i + (slot : ℤ) * pitch)
    (hUpper : ∀ i ∉ cuts, origin i + ((slot : ℤ) + 1) * pitch ≤ stratum.upper i) :
    ∃ D : Fin d → ℕ,
      (∀ i ∈ cuts, D i = 0) ∧ (∀ i, M ∣ D i) ∧
      (B.translate (fun j => (D j : ℤ))).IsNestedIn stratum ∧
      (∀ i ∉ cuts,
        let moved := B.translate (fun j => (D j : ℤ))
        moved.lower i = residueLaneStart M (origin i) pitch (B.lower i) slot ∧
        origin i + (slot : ℤ) * pitch ≤ moved.lower i ∧
        moved.upper i + clearance ≤ origin i + ((slot : ℤ) + 1) * pitch) := by
  have hex (i : Fin d) : ∃ D : ℕ, M ∣ D ∧
      (i ∈ cuts → D = 0) ∧
      (i ∉ cuts →
        (D : ℤ) + B.lower i = residueLaneStart M (origin i) pitch (B.lower i) slot ∧
        origin i + (slot : ℤ) * pitch ≤ (D : ℤ) + B.lower i ∧
        (D : ℤ) + B.upper i + clearance ≤ origin i + ((slot : ℤ) + 1) * pitch) := by
    by_cases hi : i ∈ cuts
    · exact ⟨0, dvd_zero _, fun _ => rfl, fun hn => False.elim (hn hi)⟩
    · obtain ⟨D, _, hd, hlo, _, _, hright, _, _⟩ :=
        exists_compactRelocation_toResidueLane M hM B stratum i hB (origin i) pitch clearance
          slot hClearance (hAfter i hi) (hWidth i hi) (hLower i hi) (hUpper i hi)
      have hAt := (residueLaneStart_spec M hM (origin i) pitch (B.lower i) slot).1
      refine ⟨D, hd, fun h => False.elim (hi h), fun _ => ?_⟩
      simp only [HalfOpenLatticeBox.translate, Pi.add_apply, Pi.single_eq_same] at hlo hright
      exact ⟨hlo, hAt.trans_eq hlo.symm, hright⟩
  choose D hd hcut hfree using hex
  refine ⟨D, fun i hi => hcut i hi, hd, ?_, ?_⟩
  · intro i
    by_cases hi : i ∈ cuts
    · simpa only [HalfOpenLatticeBox.translate, Pi.add_apply, hcut i hi, Nat.cast_zero, zero_add]
        using hB i
    · have h := hfree i hi
      have hl := hLower i hi
      have hu := hUpper i hi
      have hw := (hB i).2.1
      change stratum.lower i ≤ (D i : ℤ) + B.lower i ∧
        (D i : ℤ) + B.lower i ≤ (D i : ℤ) + B.upper i ∧
        (D i : ℤ) + B.upper i ≤ stratum.upper i
      exact ⟨by omega, by omega, by omega⟩
  · intro i hi
    exact hfree i hi

end ContinuousRectangleTilings
