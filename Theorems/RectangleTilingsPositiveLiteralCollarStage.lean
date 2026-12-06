import Theorems.RectangleTilingsStationaryArrayHold

/-! Turn a checked literal collar filler into a stage retaining the actual array. -/

set_option autoImplicit false
set_option maxHeartbeats 3500000
noncomputable section

namespace ContinuousRectangleTilings.ProjectedArray.PositiveArrayStage

open scoped Classical

/-- The collar compiler removes the whole positive bridges, including ends
outside its slab. Only their literal intersection with the slab is reserved
by the stage. Array keys, footprints, and individual heights remain unchanged. -/
theorem constantInventory_of_literal_collar
    {P : Finset (Box 4)} {movie : Fin 4} {scale : ℕ}
    (A : ArrayBoundary P movie scale) (base physical : Finset (Site 3))
    (bridges : Finset (Site 4)) (start : ℤ) (height : ℕ)
    (hPhysical : physical ⊆ base)
    (hFits : A.Fits (base \ physical) height)
    (hSafe : bridges ∩ extrudedRegion movie start height base ⊆
      extrudedRegion movie start height (base \ (physical ∪ A.footprintSupport)))
    (hTile : FiniteRegionTiling P
      (extrudedRegion movie start height (base \ A.footprintSupport) \
        (extrudedRegion movie start height physical ∪ bridges))) :
    PositiveArrayStage base A A
      (extrudedRegion movie start height physical ∪
        bridges ∩ extrudedRegion movie start height base) start height := by
  let reserve := bridges ∩ extrudedRegion movie start height base
  have hFit : A.Fits base height := fun p hp =>
    ⟨(hFits p hp).1, (hFits p hp).2.trans Finset.sdiff_subset⟩
  have hFull := A.below_union_above_eq_full_support start height
    (fun p hp => (hFits p hp).1)
  refine ⟨hFit, hFit, ?_, ?_, ?_, ?_⟩
  · exact Finset.union_subset
      (fun u hu => by
        obtain ⟨hl, hh, hp⟩ := (mem_extrudedRegion _ _ _ _ _).mp hu
        exact (mem_extrudedRegion _ _ _ _ _).mpr ⟨hl, hh, hPhysical hp⟩)
      Finset.inter_subset_right
  · apply Finset.disjoint_left.mpr
    intro u hu hv
    obtain ⟨p, hp, hu⟩ := Finset.mem_biUnion.mp hu
    obtain ⟨q, hq, hv⟩ := Finset.mem_biUnion.mp hv
    have hl := (mem_extrudedRegion _ _ _ _ _).mp hu
    have hr := (mem_extrudedRegion _ _ _ _ _).mp hv
    by_cases he : p = q
    · subst q
      exact (not_lt_of_ge hr.1) hl.2.1
    · exact Finset.disjoint_left.mp (A.disjoint hp hq he) hl.2.2 hr.2.2
  · rw [hFull]
    apply Finset.disjoint_left.mpr
    intro u hu hv
    have hArray := ((mem_extrudedRegion _ _ _ _ _).mp hv).2.2
    rcases Finset.mem_union.mp hu with hu | hu
    · have hP := ((mem_extrudedRegion _ _ _ _ _).mp hu).2.2
      obtain ⟨p, hp, hFoot⟩ := Finset.mem_biUnion.mp hArray
      exact (Finset.mem_sdiff.mp ((hFits p hp).2 hFoot)).2 hP
    · have hFree := ((mem_extrudedRegion _ _ _ _ _).mp (hSafe hu)).2.2
      exact (Finset.mem_sdiff.mp hFree).2 (Finset.mem_union_right _ hArray)
  · rw [hFull]
    have hRegion :
        extrudedRegion movie start height (base \ A.footprintSupport) \
          (extrudedRegion movie start height physical ∪ bridges) =
        extrudedRegion movie start height base \
          ((extrudedRegion movie start height physical ∪ reserve) ∪
            extrudedRegion movie start height A.footprintSupport) := by
      ext u
      simp only [reserve, Finset.mem_sdiff, Finset.mem_union, Finset.mem_inter,
        mem_extrudedRegion]
      tauto
    exact hRegion ▸ hTile

end ContinuousRectangleTilings.ProjectedArray.PositiveArrayStage
