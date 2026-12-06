import Theorems.RectangleTilingsStationaryArrayHold

/-! Restore actual disjoint outer run annuli in a wrapped cap stage. -/

set_option autoImplicit false
set_option maxHeartbeats 3100000
noncomputable section

namespace ContinuousRectangleTilings.ProjectedArray.PositiveArrayStage

open scoped Classical

/-- After the coarse/annular chart fills outside the outer reserves,
the actual positive annulus compiler restores each E\R. This leaves
the original inner run union, all fixed native holes, and the actual
array boundaries unchanged. The annulus hypothesis is the local
compiler output, not a tiling of the complete cap. -/
theorem restore_foreign_annuli {P : Finset (Box 4)} {movie : Fin 4} {scale : ℕ}
    {ι : Type*} (I : Finset ι) (inner outer : ι → HalfOpenLatticeBox 3)
    (base fixed : Finset (Site 3)) (A B : ArrayBoundary P movie scale) (start : ℤ) (height : ℕ)
    (hNested : ∀ r ∈ I, (inner r).IsNestedIn (outer r))
    (hApart : (I : Set ι).PairwiseDisjoint fun r => (outer r).finsetCells)
    (hFixed : Disjoint fixed (I.biUnion fun r => (outer r).finsetCells))
    (hStage : PositiveArrayStage base A B
      (extrudedRegion movie start height (fixed ∪ I.biUnion (fun r => (outer r).finsetCells))) start height)
    (hAnnulus : ∀ r ∈ I, FiniteRegionTiling P
      (extrudedRegion movie start height ((outer r).finsetCells \ (inner r).finsetCells))) :
    PositiveArrayStage base A B
      (extrudedRegion movie start height (fixed ∪ I.biUnion (fun r => (inner r).finsetCells))) start height := by
  let raw := fixed ∪ I.biUnion (fun r => (inner r).finsetCells)
  let annuli := I.biUnion fun r => (outer r).finsetCells \ (inner r).finsetCells
  have hCover : fixed ∪ I.biUnion (fun r => (outer r).finsetCells) = raw ∪ annuli := by
    ext u
    simp only [raw, annuli, Finset.mem_union, Finset.mem_biUnion, Finset.mem_sdiff]
    constructor
    · rintro (hu | ⟨r, hr, hu⟩)
      · exact Or.inl (Or.inl hu)
      · by_cases hi : u ∈ (inner r).finsetCells
        · exact Or.inl (Or.inr ⟨r, hr, hi⟩)
        · exact Or.inr ⟨r, hr, hu, hi⟩
    · rintro ((hu | ⟨r, hr, hu⟩) | ⟨r, hr, hu, _⟩)
      · exact Or.inl hu
      · exact Or.inr ⟨r, hr, (hNested r hr).finsetCells_subset hu⟩
      · exact Or.inr ⟨r, hr, hu⟩
  have hDisjoint : Disjoint raw annuli := by
    apply Finset.disjoint_left.mpr
    intro u hu hv
    obtain ⟨r, hr, hCell⟩ := Finset.mem_biUnion.mp hv
    obtain ⟨ho, hn⟩ := Finset.mem_sdiff.mp hCell
    rcases Finset.mem_union.mp hu with hu | hu
    · exact Finset.disjoint_left.mp hFixed hu (Finset.mem_biUnion.mpr ⟨r, hr, ho⟩)
    · obtain ⟨s, hs, hu⟩ := Finset.mem_biUnion.mp hu
      by_cases he : r = s
      · subst s
        exact hn hu
      · exact Finset.disjoint_left.mp (hApart hr hs he) ho ((hNested s hs).finsetCells_subset hu)
  have hShell : FiniteRegionTiling P (extrudedRegion movie start height annuli) := by
    unfold annuli
    rw [extrudedRegion_biUnion]
    apply FiniteRegionTiling.biUnion
    · intro r hr s hs hn
      exact extrudedRegion_disjoint movie start height
        ((hApart hr hs hn).mono Finset.sdiff_subset Finset.sdiff_subset)
    · exact hAnnulus
  have hReserve : extrudedRegion movie start height (fixed ∪ I.biUnion (fun r => (outer r).finsetCells)) =
      extrudedRegion movie start height raw ∪ extrudedRegion movie start height annuli := by
    rw [hCover]
    ext u
    simp only [mem_extrudedRegion, Finset.mem_union]
    tauto
  rw [hReserve] at hStage
  exact hStage.restoreReserve (extrudedRegion_disjoint movie start height hDisjoint) hShell

end ContinuousRectangleTilings.ProjectedArray.PositiveArrayStage
