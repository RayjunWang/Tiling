import Theorems.RectangleTilingsMixedStationaryWaiting
import Theorems.RectangleTilingsNativeForeignClearance

/-! The bounded columns of the machine collar consist of the original
physical holes and the exact shared-room array footprints. -/

set_option autoImplicit false
set_option maxHeartbeats 6200000
noncomputable section

namespace ContinuousRectangleTilings.ProjectedArray
open scoped Classical

theorem ArrayBoundary.nativeColumns_with_unchangedPhysical {ι : Type} {P : Finset (Box 4)}
    {movie : Fin 4} {scale : ℕ} (U : ArrayBoundary P movie scale)
    (M : ℕ+) (hM : ∀ T ∈ P, ∀ j, (T j : ℕ) ∣ (M : ℕ))
    (A room : HalfOpenLatticeBox 3) (I : Finset ι) (B : ι → HalfOpenLatticeBox 3)
    (minimum bound count : ℕ) (guard : ℤ)
    (hMinimum : minimum ≤ scale) (hBound : scale * (M : ℕ) ≤ bound) (hGuard : 0 ≤ guard)
    (hCount : I.card + U.carriers.card ≤ count)
    (hRoom : room.IsNestedIn A)
    (hRoomWall : ∀ j, A.lower j + guard ≤ room.lower j ∧ room.upper j + guard ≤ A.upper j)
    (hTrack : ∀ p ∈ U.carriers, (arrayFootprint movie (U.atom p) scale).IsNestedIn room)
    (hTrackPair : (U.carriers : Set (ArrayCarrier P)).Pairwise fun p q =>
      (arrayFootprint movie (U.atom p) scale).SeparatedBy (arrayFootprint movie (U.atom q) scale) guard)
    (hOld : ∀ p ∈ I, (B p).IsNestedIn A)
    (hOldWidth : ∀ p ∈ I, ∀ j, (minimum : ℤ) ≤ (B p).upper j - (B p).lower j ∧
      (B p).upper j - (B p).lower j ≤ (bound : ℤ))
    (hOldWall : ∀ p ∈ I, ∀ j, ((B p).lower j = A.lower j ∨ guard ≤ (B p).lower j - A.lower j) ∧
      ((B p).upper j = A.upper j ∨ guard ≤ A.upper j - (B p).upper j))
    (hOldPair : (I : Set ι).Pairwise fun p q => (B p).SeparatedBy (B q) guard)
    (hOldRoom : ∀ p ∈ I, room.SeparatedBy (B p) guard) :
    let K := I.disjSum U.carriers
    let boxes := Sum.elim B (fun p => arrayFootprint movie (U.atom p) scale)
    let physical := I.biUnion (fun p => (B p).finsetCells)
    let raw := physical ∪ U.footprintSupport
    K.card ≤ count ∧
    (K.biUnion fun p => (boxes p).finsetCells) = raw ∧
    (∀ p ∈ K, (boxes p).IsNestedIn A) ∧
    (∀ p ∈ K, ∀ j, (minimum : ℤ) ≤ (boxes p).upper j - (boxes p).lower j ∧
      (boxes p).upper j - (boxes p).lower j ≤ (bound : ℤ)) ∧
    (∀ p ∈ K, ∀ j, ((boxes p).lower j = A.lower j ∨ guard ≤ (boxes p).lower j - A.lower j) ∧
      ((boxes p).upper j = A.upper j ∨ guard ≤ A.upper j - (boxes p).upper j)) ∧
    ((K : Set (ι ⊕ ArrayCarrier P)).Pairwise fun p q => (boxes p).SeparatedBy (boxes q) guard) ∧
    (finiteRegionCharge (deleteAxisPalette P movie) (A.finsetCells \ physical) = 0 →
      finiteRegionCharge (deleteAxisPalette P movie) (A.finsetCells \ raw) = 0) := by
  intro K boxes physical raw
  have hNested (p : ι ⊕ ArrayCarrier P) (hp : p ∈ K) : (boxes p).IsNestedIn A := by
    cases p with
    | inl p => exact hOld p (Finset.inl_mem_disjSum.mp hp)
    | inr p =>
      intro j
      obtain ⟨hl, hw, hu⟩ := hTrack p (Finset.inr_mem_disjSum.mp hp) j
      exact ⟨(hRoom j).1.trans hl, hw, hu.trans (hRoom j).2.2⟩
  refine ⟨by rw [Finset.card_disjSum]; exact hCount, ?_, hNested, ?_, ?_, ?_, ?_⟩
  · ext u
    simp only [raw, physical, ArrayBoundary.footprintSupport, Finset.mem_union, Finset.mem_biUnion]
    constructor
    · rintro ⟨p | p, hp, hu⟩
      · exact Or.inl ⟨p, Finset.inl_mem_disjSum.mp hp, hu⟩
      · exact Or.inr ⟨p, Finset.inr_mem_disjSum.mp hp, hu⟩
    · rintro (⟨p, hp, hu⟩ | ⟨p, hp, hu⟩)
      · exact ⟨.inl p, Finset.inl_mem_disjSum.mpr hp, hu⟩
      · exact ⟨.inr p, Finset.inr_mem_disjSum.mpr hp, hu⟩
  · intro p hp j
    cases p with
    | inl p => exact hOldWidth p (Finset.inl_mem_disjSum.mp hp) j
    | inr p =>
      change (minimum : ℤ) ≤ (arrayFootprint movie (U.atom p) scale).upper j -
        (arrayFootprint movie (U.atom p) scale).lower j ∧
        (arrayFootprint movie (U.atom p) scale).upper j -
          (arrayFootprint movie (U.atom p) scale).lower j ≤ (bound : ℤ)
      rw [arrayFootprint_width]
      have hSide : (deleteAxisBox movie p.1.val j : ℕ) ≤ (M : ℕ) :=
        Nat.le_of_dvd M.pos (hM p.1.val p.1.property (movie.succAbove j))
      exact ⟨Int.ofNat_le.mpr (hMinimum.trans (Nat.le_mul_of_pos_right _ (deleteAxisBox movie p.1.val j).pos)),
        Int.ofNat_le.mpr ((Nat.mul_le_mul_left scale hSide).trans hBound)⟩
  · intro p hp j
    cases p with
    | inl p => exact hOldWall p (Finset.inl_mem_disjSum.mp hp) j
    | inr p =>
      have h := hTrack p (Finset.inr_mem_disjSum.mp hp) j
      have hG := hRoomWall j
      change ((arrayFootprint movie (U.atom p) scale).lower j = A.lower j ∨
        guard ≤ (arrayFootprint movie (U.atom p) scale).lower j - A.lower j) ∧
        ((arrayFootprint movie (U.atom p) scale).upper j = A.upper j ∨
          guard ≤ A.upper j - (arrayFootprint movie (U.atom p) scale).upper j)
      exact ⟨Or.inr (by have := h.1; omega), Or.inr (by have := h.2.2; omega)⟩
  · intro p hp q hq hn
    cases p with
    | inl p =>
      have hp := Finset.inl_mem_disjSum.mp hp
      cases q with
      | inl q => exact hOldPair hp (Finset.inl_mem_disjSum.mp hq) (fun he => hn (congrArg Sum.inl he))
      | inr q => exact ((hOldRoom p hp).subbox_left (hTrack q (Finset.inr_mem_disjSum.mp hq))).symm
    | inr p =>
      have hp := Finset.inr_mem_disjSum.mp hp
      cases q with
      | inl q => exact (hOldRoom q (Finset.inl_mem_disjSum.mp hq)).subbox_left (hTrack p hp)
      | inr q => exact hTrackPair hp (Finset.inr_mem_disjSum.mp hq) (fun he => hn (congrArg Sum.inr he))
  · intro hZero
    have hSubset : U.footprintSupport ⊆ A.finsetCells \ physical := by
      apply Finset.biUnion_subset.mpr
      intro p hp
      intro u hu
      have hIn := (hTrack p hp).finsetCells_subset hu
      have hSep (v : ι) (hv : v ∈ I) : u ∉ (B v).finsetCells :=
        Finset.disjoint_left.mp ((hOldRoom v hv).disjoint_finsetCells hGuard) hIn
      refine Finset.mem_sdiff.mpr ⟨hRoom.finsetCells_subset hIn, ?_⟩
      intro h
      obtain ⟨v, hv, hu⟩ := Finset.mem_biUnion.mp h
      exact hSep v hv hu
    have hTile : FiniteRegionTiling (deleteAxisPalette P movie) U.footprintSupport :=
      FiniteRegionTiling.biUnion U.carriers _ U.disjoint (fun p _ => arrayFootprint_positive movie (U.atom p) scale)
    have he : A.finsetCells \ raw = (A.finsetCells \ physical) \ U.footprintSupport := by
      ext u
      simp only [raw, Finset.mem_sdiff, Finset.mem_union]
      tauto
    rw [he, finiteRegionCharge_sdiff_of_subset _ _ _ hSubset, hZero, hTile.charge_eq_zero, sub_zero]

end ContinuousRectangleTilings.ProjectedArray
