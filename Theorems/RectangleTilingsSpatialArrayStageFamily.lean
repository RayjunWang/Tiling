import Theorems.RectangleTilingsSpatialArrayStages

/-! Combine all simultaneous array rooms into a single exact array stage. -/

set_option autoImplicit false
set_option maxHeartbeats 2600000
noncomputable section

namespace ContinuousRectangleTilings.ProjectedArray.PositiveArrayStage

variable {P : Finset (Box 4)} {movie : Fin 4} {scale : ℕ} {start : ℤ} {height : ℕ}

/-- Independent positive rooms give one stage with the literal union of
the placed interfaces and outlets. The interface readback is available
both as a region and carrier-by-carrier. -/
theorem exists_spatialBiUnion {ι : Type*} (I : Finset ι) (base : ι → Finset (Site 3))
    (A B : ι → ArrayBoundary P movie scale) (R : ι → Finset (Site 4))
    (hApart : (I : Set ι).PairwiseDisjoint base) (hScale : 0 < scale)
    (hStage : ∀ j ∈ I, PositiveArrayStage (base j) (A j) (B j) (R j) start height) :
    ∃ X Y : ArrayBoundary P movie scale,
      X.carriers = I.biUnion (fun j => (A j).carriers) ∧
      Y.carriers = I.biUnion (fun j => (B j).carriers) ∧
      (∀ j ∈ I, ∀ p ∈ (A j).carriers, X.height p = (A j).height p) ∧
      (∀ j ∈ I, ∀ p ∈ (B j).carriers, Y.height p = (B j).height p) ∧
      PositiveArrayStage (I.biUnion base) X Y (I.biUnion R) start height := by
  classical
  induction I using Finset.induction_on with
  | empty =>
    let E := ArrayBoundary.empty P movie scale
    have hl : E.below start = ∅ := by simp [E, ArrayBoundary.empty, ArrayBoundary.below, arrayInputPrefix]
    have hu : E.above start height = ∅ := by simp [E, ArrayBoundary.empty, ArrayBoundary.above, arrayOutputTail]
    have he : extrudedRegion movie start height (∅ : Finset (Site 3)) = ∅ := by
      ext u
      simp [mem_extrudedRegion]
    refine ⟨E, E, by simp [E, ArrayBoundary.empty], by simp [E, ArrayBoundary.empty], by simp, by simp, ?_⟩
    simp only [Finset.biUnion_empty]
    refine ⟨by simp [E, ArrayBoundary.Fits, ArrayBoundary.empty],
      by simp [E, ArrayBoundary.Fits, ArrayBoundary.empty], Finset.empty_subset _, ?_, by simp, ?_⟩
    · simp [hl, hu]
    · simpa [he, hl, hu] using FiniteRegionTiling.empty P
  | @insert j I hj ih =>
    have hNewApart : Disjoint (base j) (I.biUnion base) := by
      apply Finset.disjoint_left.mpr
      intro u hu hv
      obtain ⟨k, hk, huv⟩ := Finset.mem_biUnion.mp hv
      have hk' : j ≠ k := fun he => hj (he.symm ▸ hk)
      exact Finset.disjoint_left.mp (hApart (Finset.mem_insert_self _ _)
        (Finset.mem_insert_of_mem hk) hk') hu huv
    obtain ⟨X, Y, hX, hY, hHX, hHY, ht⟩ := ih
      (fun _ hp _ hq hn => hApart (Finset.mem_insert_of_mem hp) (Finset.mem_insert_of_mem hq) hn)
      (fun k hk => hStage k (Finset.mem_insert_of_mem hk))
    let L := hStage j (Finset.mem_insert_self _ _)
    let X' := (A j).spatialUnion X L.inputFits ht.inputFits hNewApart
    let Y' := (B j).spatialUnion Y L.outputFits ht.outputFits hNewApart
    have keep {U V : ArrayBoundary P movie scale} {area : Finset (Site 3)}
        (hU : U.Fits (base j) height) (hV : V.Fits area height) (hD : Disjoint (base j) area)
        (p : ArrayCarrier P) (hVmem : p ∈ V.carriers) : p ∉ U.carriers := by
      intro hUmem
      exact Finset.disjoint_left.mp (ArrayBoundary.disjointCarriers hU hV hD hScale) hUmem hVmem
    refine ⟨X', Y', ?_, ?_, ?_, ?_, ?_⟩
    · simp only [X', ArrayBoundary.spatialUnion, Finset.biUnion_insert, hX]
    · simp only [Y', ArrayBoundary.spatialUnion, Finset.biUnion_insert, hY]
    · intro k hk p hp
      rcases Finset.mem_insert.mp hk with rfl | hk
      · simp [X', ArrayBoundary.spatialUnion, hp]
      · have hm : p ∈ X.carriers := by rw [hX]; exact Finset.mem_biUnion.mpr ⟨k, hk, hp⟩
        have hn := keep L.inputFits ht.inputFits hNewApart p hm
        simp [X', ArrayBoundary.spatialUnion, hn, hHX k hk p hp]
    · intro k hk p hp
      rcases Finset.mem_insert.mp hk with rfl | hk
      · simp [Y', ArrayBoundary.spatialUnion, hp]
      · have hm : p ∈ Y.carriers := by rw [hY]; exact Finset.mem_biUnion.mpr ⟨k, hk, hp⟩
        have hn := keep L.outputFits ht.outputFits hNewApart p hm
        simp [Y', ArrayBoundary.spatialUnion, hn, hHY k hk p hp]
    · simpa only [Finset.biUnion_insert, X', Y'] using L.spatialUnion ht hNewApart hScale

end ContinuousRectangleTilings.ProjectedArray.PositiveArrayStage

