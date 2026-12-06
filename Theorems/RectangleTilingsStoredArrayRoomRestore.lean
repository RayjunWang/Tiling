import Theorems.RectangleTilingsPositiveMovieSlices
import Theorems.RectangleTilingsPeriodicRoomArrayUpdates
import Theorems.RectangleTilingsStationaryArrayHold

/-! A whole periodic holding room can be reserved in a later atlas, then positively restored around its actual arrays. -/
set_option autoImplicit false
set_option maxHeartbeats 4500000
noncomputable section

namespace ContinuousRectangleTilings

open ProjectedArray

/-- The density requirement inside a stored room only involves the
uniform projected filler gap. It does not grow with the later chart
mesh used to remember the entire room as one obstacle. -/
theorem TwoAxisCondition.exists_positiveStoredArrayRoom_three {P : Finset (Box 4)}
    (hP : TwoAxisCondition P) (movie : Fin 4) :
    ∃ D : ℕ, 0 < D ∧ ∀ (M : ℕ+) (_hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)),
      D ≤ (M : ℕ) → ∃ minimum : ℕ, 0 < minimum ∧
      ∀ scale : ℕ, minimum ≤ scale → ∀ maxCount : ℕ, ∃ gap room : ℕ,
        ∀ (B : HalfOpenLatticeBox 3) (A : ArrayBoundary P movie scale),
        (∀ j, (room : ℤ) ≤ B.upper j - B.lower j) →
        (∀ j, (M : ℤ) ∣ B.upper j - B.lower j) → A.carriers.card ≤ maxCount →
        (∀ p ∈ A.carriers, ∀ j,
          B.lower j + (gap : ℤ) ≤ (arrayFootprint movie (A.atom p) scale).lower j ∧
          (arrayFootprint movie (A.atom p) scale).upper j + (gap : ℤ) ≤ B.upper j) →
        ((A.carriers : Set (ArrayCarrier P)).Pairwise fun p q =>
          (arrayFootprint movie (A.atom p) scale).SeparatedBy
            (arrayFootprint movie (A.atom q) scale) (gap : ℤ)) →
        FiniteRegionTiling (ContinuousRectangleTilings.deleteAxisPalette P movie) (B.finsetCells \ A.footprintSupport) := by
  obtain ⟨D, hD, fill⟩ := ProjectedArray.TwoAxisCondition.exists_periodicRoom_arrayUpdates_four hP movie
  refine ⟨D, hD, fun M hM hDM => ?_⟩
  obtain ⟨minimum, hMin, fill⟩ := fill M hM hDM
  refine ⟨minimum, hMin, fun scale hScale maxCount => ?_⟩
  obtain ⟨gap, room, fill⟩ := fill scale hScale maxCount
  refine ⟨gap, room, ?_⟩
  intro B A hWidth hPeriod hCount hMargin hSep
  let Z : ArrayBoundary P movie scale := { A with height := fun _ => 0 }
  have h := fill B Z (fun _ => 0) 0 M hWidth hPeriod hCount hMargin hSep (dvd_refl _)
    (fun _ _ => Nat.zero_le _) (fun _ _ => dvd_zero _)
  have hBelow : Z.below 0 = ∅ := by
    unfold ArrayBoundary.below arrayInputPrefix
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro u hu
    obtain ⟨p, _, hp⟩ := Finset.mem_biUnion.mp hu
    have hh := (mem_extrudedRegion _ _ _ _ u).mp hp
    change (0 : ℤ) ≤ u movie ∧ u movie < 0 ∧ _ at hh
    omega
  have hAbove : (Z.upwardBy (fun _ => 0)).above 0 M =
      extrudedRegion movie 0 M A.footprintSupport := by
    unfold ArrayBoundary.above arrayOutputTail ArrayBoundary.footprintSupport
    rw [extrudedRegion_biUnion]
    apply Finset.biUnion_congr rfl
    intro p _
    simp [Z, ArrayBoundary.upwardBy, ArrayBoundary.atom, arrayFootprint]
  have hTile := h.positive
  rw [hBelow, hAbove] at hTile
  simp only [Finset.empty_union, ← extrudedRegion_sdiff_set] at hTile
  have hSlice := hTile.movieSlice movie 0
  have e : projectedRegionSlice movie 0 (extrudedRegion movie 0 M (B.finsetCells \ A.footprintSupport)) =
      B.finsetCells \ A.footprintSupport := by
    ext x
    exact (mem_projectedRegionSlice_extrudedRegion movie 0 0 M _ x).trans
      (and_iff_right ⟨le_rfl, by simpa only [zero_add] using Int.natCast_pos.mpr M.pos⟩)
  rw [e] at hSlice
  exact hSlice

/-- Restore each independently positive holding room after tiling the
common exterior. The literal old footprints alone remain reserved. -/
theorem FiniteRegionTiling.restoreStoredArrayRoomInteriors
    {Q : Finset (Box 3)} {κ : Type} (I : Finset κ)
    (V U : κ → Finset (Site 3)) (base excluded : Finset (Site 3))
    (hV : (I : Set κ).PairwiseDisjoint V)
    (hFit : ∀ p ∈ I, V p ⊆ base \ excluded)
    (hU : ∀ p ∈ I, U p ⊆ V p)
    (hInterior : ∀ p ∈ I, FiniteRegionTiling Q (V p \ U p))
    (hExterior : FiniteRegionTiling Q (base \ (excluded ∪ I.biUnion V))) :
    FiniteRegionTiling Q (base \ (excluded ∪ I.biUnion U)) := by
  classical
  let patch := I.biUnion fun p => V p \ U p
  have hPatch : FiniteRegionTiling Q patch := by
    apply FiniteRegionTiling.biUnion
    · intro p hp q hq hn
      exact (hV hp hq hn).mono Finset.sdiff_subset Finset.sdiff_subset
    · exact hInterior
  have hDisj : Disjoint (base \ (excluded ∪ I.biUnion V)) patch := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    obtain ⟨p, hp, hu⟩ := Finset.mem_biUnion.mp hy
    exact (Finset.mem_sdiff.mp hx).2 (Finset.mem_union_right _
      (Finset.mem_biUnion.mpr ⟨p, hp, (Finset.mem_sdiff.mp hu).1⟩))
  have hEq : (base \ (excluded ∪ I.biUnion V)) ∪ patch = base \ (excluded ∪ I.biUnion U) := by
    ext x
    constructor
    · intro hx
      rcases Finset.mem_union.mp hx with hx | hx
      · obtain ⟨hb, h⟩ := Finset.mem_sdiff.mp hx
        refine Finset.mem_sdiff.mpr ⟨hb, ?_⟩
        rintro hh
        rcases Finset.mem_union.mp hh with hh | hh
        · exact h (Finset.mem_union_left _ hh)
        · obtain ⟨p, hp, hpU⟩ := Finset.mem_biUnion.mp hh
          exact h (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨p, hp, hU p hp hpU⟩))
      · obtain ⟨p, hp, hx⟩ := Finset.mem_biUnion.mp hx
        have hxF := Finset.mem_sdiff.mp (hFit p hp (Finset.mem_sdiff.mp hx).1)
        refine Finset.mem_sdiff.mpr ⟨hxF.1, ?_⟩
        rintro he
        rcases Finset.mem_union.mp he with he | he
        · exact hxF.2 he
        · obtain ⟨q, hq, hqU⟩ := Finset.mem_biUnion.mp he
          by_cases e : p = q
          · subst q
            exact (Finset.mem_sdiff.mp hx).2 hqU
          · exact Finset.disjoint_left.mp (hV hp hq e) (Finset.mem_sdiff.mp hx).1 (hU q hq hqU)
    · intro hx
      obtain ⟨hb, h⟩ := Finset.mem_sdiff.mp hx
      by_cases hRoom : x ∈ I.biUnion V
      · obtain ⟨p, hp, hpV⟩ := Finset.mem_biUnion.mp hRoom
        exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨p, hp,
          Finset.mem_sdiff.mpr ⟨hpV, fun hu => h (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨p, hp, hu⟩))⟩⟩)
      · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hb, fun hu => (Finset.mem_union.mp hu).elim
          (fun he => h (Finset.mem_union_left _ he)) hRoom⟩)
  exact hEq ▸ hExterior.union hPatch hDisj

end ContinuousRectangleTilings
