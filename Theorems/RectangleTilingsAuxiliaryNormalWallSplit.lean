import Theorems.RectangleTilingsPeriodicSourceWallSplit
import Theorems.RectangleTilingsAuxiliaryBaseCompiler

/-! Refine each input cover along its own periodic primitive normals. -/

set_option autoImplicit false
set_option maxHeartbeats 3800000
noncomputable section

namespace ContinuousRectangleTilings.HalfOpenLatticeBox

/-- A primitive meeting an ambient wall along its normal retains the
prescribed length along that same coordinate. -/
def NormalContactWidth {d : ℕ} (X A : HalfOpenLatticeBox d) (normal : Fin d) (width : ℕ) : Prop :=
  (X.lower normal = A.lower normal ∨ X.upper normal = A.upper normal) →
    (width : ℤ) ≤ X.upper normal - X.lower normal

end ContinuousRectangleTilings.HalfOpenLatticeBox

namespace ContinuousRectangleTilings.AuxiliaryBasePrimitiveCover

theorem exists_wallSplit_with_indexed_minimum {M transverse bound buffer : ℕ} {U : Finset (Site 3)}
    (C : AuxiliaryBasePrimitiveCover M transverse bound U) (A : HalfOpenLatticeBox 3)
    (minimum : Fin C.count → ℕ)
    (hM : 0 < M) (hTransverse : 0 < transverse) (hMinimum : ∀ p, 0 < minimum p) (hBuffer : 0 < buffer)
    (hNormal : ∀ p, (minimum p : ℤ) ≤ (C.box p).upper (C.normal p) - (C.box p).lower (C.normal p))
    (hAmbient : U ⊆ A.finsetCells)
    (hRoom : ∀ p, let j := C.normal p
      2 * (buffer : ℤ) + 2 * (max (minimum p : ℤ) (buffer : ℤ)) + (M : ℤ) ≤ A.upper j - A.lower j)
    (hWall : ∀ p, (C.box p).NormalWallMargins A (C.normal p) buffer) :
    ∃ D : AuxiliaryBasePrimitiveCover M transverse (2 * bound) U,
      ∃ origin : Fin D.count → Fin C.count,
        (∀ q, D.normal q = C.normal (origin q) ∧ (D.box q).IsNestedIn (C.box (origin q)) ∧
          (D.box q).lower (D.normal q) ≡ (C.box (origin q)).lower (D.normal q) [ZMOD (M : ℤ)]) ∧
        (∀ q, (D.box q).NormalWallMargins A (D.normal q) buffer) ∧
        (∀ q, (minimum (origin q) : ℤ) ≤ (D.box q).upper (D.normal q) - (D.box q).lower (D.normal q)) ∧
        ∀ q, (buffer : ℤ) ≤ (D.box q).lower (D.normal q) - A.lower (D.normal q) ∨
          (buffer : ℤ) ≤ A.upper (D.normal q) - (D.box q).upper (D.normal q) := by
  classical
  have hPos (p : Fin C.count) (j : Fin 3) : (C.box p).lower j < (C.box p).upper j := by
    by_cases hj : j = C.normal p
    · subst j
      exact (C.geometry p).supportPositive
    · exact sub_pos.mp ((Int.natCast_pos.mpr hTransverse).trans_le ((C.geometry p).transverseFat j hj))
  have hSub (p : Fin C.count) : (C.box p).finsetCells ⊆ U := by
    intro x hx
    have h : x ∈ Finset.univ.biUnion (fun q => (C.box q).finsetCells) :=
      Finset.mem_biUnion.mpr ⟨p, Finset.mem_univ _, hx⟩
    rwa [C.cover] at h
  have hNest (p : Fin C.count) : (C.box p).IsNestedIn A := fun j => by
    obtain ⟨hl, hu⟩ := HalfOpenLatticeBox.endpoint_bounds_of_finset_subset (hPos p) ((hSub p).trans hAmbient) j
    exact ⟨hl, (hPos p j).le, hu⟩
  choose S hL using fun p : Fin C.count => A.exists_periodicSourceWallSplit (C.box p) (C.normal p) M (minimum p) buffer hM hBuffer
    (hNest p) (hPos p) (hNormal p) (C.geometry p).supportPeriod (hWall p) (hRoom p)
  let K := Σ p : Fin C.count, ↥(S p).sides
  let e : Fin (Fintype.card K) ≃ K := (Fintype.equivFin K).symm
  let B (q : K) := (S q.1).part q.2.val
  let N (q : K) := C.normal q.1
  have hCount : Fintype.card K ≤ 2 * bound := by
    change Fintype.card (Σ p : Fin C.count, ↥(S p).sides) ≤ 2 * bound
    rw [Fintype.card_sigma]
    calc
      _ ≤ ∑ _ : Fin C.count, 2 := Finset.sum_le_sum fun p _ => by simpa only [Fintype.card_coe] using (S p).card_le_two
      _ = 2 * C.count := by simp [Nat.mul_comm]
      _ ≤ _ := Nat.mul_le_mul_left 2 C.count_le
  have hDisj : Pairwise fun q r : K => Disjoint (B q).finsetCells (B r).finsetCells := by
    rintro ⟨p, s⟩ ⟨q, t⟩ h
    by_cases he : p = q
    · subst q
      exact (S p).disjoint s.property t.property (fun he => h (congrArg (Sigma.mk p) (Subtype.ext he)))
    · exact (C.disjoint he).mono ((S p).nested s.val s.property).finsetCells_subset
        ((S q).nested t.val t.property).finsetCells_subset
  have hCover : Finset.univ.biUnion (fun q => (B (e q)).finsetCells) = U := by
    ext x
    constructor
    · intro hx
      obtain ⟨q, _, hq⟩ := Finset.mem_biUnion.mp hx
      exact hSub (e q).1 (((S (e q).1).nested (e q).2.val (e q).2.property).finsetCells_subset hq)
    · intro hx
      rw [← C.cover] at hx
      obtain ⟨p, _, hp⟩ := Finset.mem_biUnion.mp hx
      rw [← (S p).union_exact] at hp
      obtain ⟨s, hs, hmem⟩ := Finset.mem_biUnion.mp hp
      refine Finset.mem_biUnion.mpr ⟨e.symm ⟨p, ⟨s, hs⟩⟩, Finset.mem_univ _, ?_⟩
      rw [e.apply_symm_apply]
      exact hmem
  let D : AuxiliaryBasePrimitiveCover M transverse (2 * bound) U :=
    { count := Fintype.card K
      count_le := hCount
      box := B ∘ e
      normal := N ∘ e
      geometry := fun q => by
        let k := e q
        let t := (S k.1)
        refine ⟨sub_pos.mp ((Int.natCast_pos.mpr (hMinimum k.1)).trans_le (t.normal_width k.2.val k.2.property)),
          t.periodic k.2.val k.2.property, ?_⟩
        intro j hj
        change j ≠ C.normal k.1 at hj
        change (transverse : ℤ) ≤ (t.part k.2.val).upper j - (t.part k.2.val).lower j
        rw [(t.transverse k.2.val k.2.property j hj).1, (t.transverse k.2.val k.2.property j hj).2]
        exact (C.geometry k.1).transverseFat j hj
      disjoint := fun _ _ h => hDisj (fun he => h (e.injective he))
      cover := hCover }
  refine ⟨D, fun q => (e q).1, ?_, ?_, ?_, ?_⟩
  · intro q
    exact ⟨rfl, (S (e q).1).nested (e q).2.val (e q).2.property, (S (e q).1).phase (e q).2.val (e q).2.property⟩
  · intro q
    exact hL (e q).1 (e q).2.val (e q).2.property
  · intro q
    exact (S (e q).1).normal_width (e q).2.val (e q).2.property
  · intro q
    exact (S (e q).1).far (e q).2.val (e q).2.property


theorem exists_wallSplit_with_minimum {M transverse bound minimum buffer : ℕ} {U : Finset (Site 3)}
    (C : AuxiliaryBasePrimitiveCover M transverse bound U) (A : HalfOpenLatticeBox 3)
    (hM : 0 < M) (hTransverse : 0 < transverse) (hMinimum : 0 < minimum) (hBuffer : 0 < buffer)
    (hNormal : ∀ p, (minimum : ℤ) ≤ (C.box p).upper (C.normal p) - (C.box p).lower (C.normal p))
    (hAmbient : U ⊆ A.finsetCells)
    (hRoom : ∀ j, 2 * (buffer : ℤ) + 2 * (max (minimum : ℤ) (buffer : ℤ)) + (M : ℤ) ≤ A.upper j - A.lower j)
    (hWall : ∀ p, (C.box p).NormalWallMargins A (C.normal p) buffer) :
    ∃ D : AuxiliaryBasePrimitiveCover M transverse (2 * bound) U,
      ∃ origin : Fin D.count → Fin C.count,
        (∀ q, D.normal q = C.normal (origin q) ∧ (D.box q).IsNestedIn (C.box (origin q)) ∧
          (D.box q).lower (D.normal q) ≡ (C.box (origin q)).lower (D.normal q) [ZMOD (M : ℤ)]) ∧
        (∀ q, (D.box q).NormalWallMargins A (D.normal q) buffer) ∧
        (∀ q, (minimum : ℤ) ≤ (D.box q).upper (D.normal q) - (D.box q).lower (D.normal q)) ∧
        ∀ q, (buffer : ℤ) ≤ (D.box q).lower (D.normal q) - A.lower (D.normal q) ∨
          (buffer : ℤ) ≤ A.upper (D.normal q) - (D.box q).upper (D.normal q) :=
  C.exists_wallSplit_with_indexed_minimum A (fun _ => minimum) hM hTransverse (fun _ => hMinimum) hBuffer hNormal hAmbient
    (fun p => hRoom (C.normal p)) hWall

theorem exists_wallSplit_with_contactWidth {M transverse bound buffer : ℕ} {U : Finset (Site 3)}
    (C : AuxiliaryBasePrimitiveCover M transverse bound U) (A : HalfOpenLatticeBox 3)
    (hM : 0 < M) (hTransverse : 0 < transverse) (hBuffer : 0 < buffer)
    (hAmbient : U ⊆ A.finsetCells)
    (hRoom : ∀ j, 4 * (buffer : ℤ) + (M : ℤ) ≤ A.upper j - A.lower j)
    (hWall : ∀ p, (C.box p).NormalWallMargins A (C.normal p) buffer)
    (hContact : ∀ p, (C.box p).NormalContactWidth A (C.normal p) buffer) :
    ∃ D : AuxiliaryBasePrimitiveCover M transverse (2 * bound) U,
      ∃ origin : Fin D.count → Fin C.count,
        (∀ q, D.normal q = C.normal (origin q) ∧ (D.box q).IsNestedIn (C.box (origin q)) ∧
          (D.box q).lower (D.normal q) ≡ (C.box (origin q)).lower (D.normal q) [ZMOD (M : ℤ)]) ∧
        (∀ q, (D.box q).NormalWallMargins A (D.normal q) buffer) ∧
        (∀ q, (buffer : ℤ) ≤ (D.box q).lower (D.normal q) - A.lower (D.normal q) ∨
          (buffer : ℤ) ≤ A.upper (D.normal q) - (D.box q).upper (D.normal q)) ∧
        ∀ q, (D.box q).NormalContactWidth A (D.normal q) buffer := by
  classical
  let contact (p : Fin C.count) :=
    (C.box p).lower (C.normal p) = A.lower (C.normal p) ∨ (C.box p).upper (C.normal p) = A.upper (C.normal p)
  let minimum (p : Fin C.count) := if contact p then buffer else 1
  have hMinPos (p : Fin C.count) : 0 < minimum p := by
    by_cases hp : contact p <;> simp [minimum, hp, hBuffer]
  have hMin (p : Fin C.count) : minimum p ≤ buffer := by
    by_cases hp : contact p
    · exact (if_pos hp).le
    · exact (if_neg hp).trans_le (Nat.succ_le_of_lt hBuffer)
  have hNormal (p : Fin C.count) : (minimum p : ℤ) ≤ (C.box p).upper (C.normal p) - (C.box p).lower (C.normal p) := by
    by_cases hp : contact p
    · rw [show minimum p = buffer from if_pos hp]
      exact hContact p hp
    · have h := (C.geometry p).supportPositive
      rw [show minimum p = 1 from if_neg hp]
      omega
  have hRoom' (p : Fin C.count) : let j := C.normal p
      2 * (buffer : ℤ) + 2 * max (minimum p : ℤ) (buffer : ℤ) + (M : ℤ) ≤ A.upper j - A.lower j := by
    dsimp only
    rw [max_eq_right (Int.ofNat_le.mpr (hMin p))]
    have h := hRoom (C.normal p)
    omega
  obtain ⟨D, origin, hOrigin, hMargins, hWidths, hFar⟩ :=
    C.exists_wallSplit_with_indexed_minimum A minimum hM hTransverse hMinPos hBuffer hNormal hAmbient hRoom' hWall
  refine ⟨D, origin, hOrigin, hMargins, hFar, fun q hc => ?_⟩
  obtain ⟨hnormal, hNest, _⟩ := hOrigin q
  have h₁ := (hNest (D.normal q)).1
  have h₂ := (hNest (D.normal q)).2.2
  obtain ⟨hl, hu⟩ := hWall (origin q)
  rw [← hnormal] at hl hu
  have hp : contact (origin q) := by
    change (C.box (origin q)).lower (C.normal (origin q)) = A.lower (C.normal (origin q)) ∨
      (C.box (origin q)).upper (C.normal (origin q)) = A.upper (C.normal (origin q))
    rw [← hnormal]
    have hBp := Int.natCast_pos.mpr hBuffer
    rcases hc with h | h
    · rcases hl with hl | hl
      · exact Or.inl hl
      · exfalso
        omega
    · rcases hu with hu | hu
      · exact Or.inr hu
      · exfalso
        omega
  have h := hWidths q
  rwa [show minimum (origin q) = buffer from if_pos hp] at h

theorem exists_wallSplit {M transverse bound buffer : ℕ} {U : Finset (Site 3)}
    (C : AuxiliaryBasePrimitiveCover M transverse bound U) (A : HalfOpenLatticeBox 3)
    (hM : 0 < M) (hTransverse : 0 < transverse) (hBuffer : 0 < buffer)
    (hAmbient : U ⊆ A.finsetCells)
    (hRoom : ∀ j, 4 * (buffer : ℤ) + (M : ℤ) ≤ A.upper j - A.lower j)
    (hWall : ∀ p, (C.box p).NormalWallMargins A (C.normal p) buffer) :
    ∃ D : AuxiliaryBasePrimitiveCover M transverse (2 * bound) U,
      ∃ origin : Fin D.count → Fin C.count,
        (∀ q, D.normal q = C.normal (origin q) ∧ (D.box q).IsNestedIn (C.box (origin q)) ∧
          (D.box q).lower (D.normal q) ≡ (C.box (origin q)).lower (D.normal q) [ZMOD (M : ℤ)]) ∧
        (∀ q, (D.box q).NormalWallMargins A (D.normal q) buffer) ∧
        ∀ q, (buffer : ℤ) ≤ (D.box q).lower (D.normal q) - A.lower (D.normal q) ∨
          (buffer : ℤ) ≤ A.upper (D.normal q) - (D.box q).upper (D.normal q) := by
  have hZ : (1 : ℤ) ≤ buffer := Int.ofNat_le.mpr hBuffer
  have hNormal (p : Fin C.count) : (1 : ℤ) ≤ (C.box p).upper (C.normal p) - (C.box p).lower (C.normal p) := by
    have h := (C.geometry p).supportPositive
    omega
  have hWide (j : Fin 3) :
      2 * (buffer : ℤ) + 2 * max ((1 : ℕ) : ℤ) (buffer : ℤ) + (M : ℤ) ≤ A.upper j - A.lower j := by
    change 2 * (buffer : ℤ) + 2 * max 1 (buffer : ℤ) + (M : ℤ) ≤ A.upper j - A.lower j
    rw [max_eq_right hZ]
    have h := hRoom j
    omega
  obtain ⟨D, origin, hOrigin, hMargins, _, hFar⟩ :=
    C.exists_wallSplit_with_minimum A hM hTransverse Nat.zero_lt_one hBuffer hNormal hAmbient hWide hWall
  exact ⟨D, origin, hOrigin, hMargins, hFar⟩

end ContinuousRectangleTilings.AuxiliaryBasePrimitiveCover
