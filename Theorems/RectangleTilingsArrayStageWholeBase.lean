import Theorems.RectangleTilingsPositiveParallelArrayMovie
import Theorems.RectangleTilingsArrayStripStreamsAvoid

/-! Insert a literal array stage into its actual positive exterior. -/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings.ProjectedArray.PositiveArrayStage

variable {P : Finset (Box 4)} {movie : Fin 4} {scale : ℕ}
variable {base exterior : Finset (Site 3)} {A B : ArrayBoundary P movie scale}
variable {localPorts physical : Finset (Site 4)} {start : ℤ} {height : ℕ}

/-- Add a disjoint projected exterior with its own literal reserve.
The input and output arrays keep their exact carrier keys and heights. -/
theorem extendBase (S : PositiveArrayStage base A B localPorts start height)
    (hScale : 0 < scale) (hDis : Disjoint base exterior)
    (hPhysical : physical ⊆ extrudedRegion movie start height exterior)
    (hFill : FiniteRegionTiling P (extrudedRegion movie start height exterior \ physical)) :
    PositiveArrayStage (base ∪ exterior) A B (localPorts ∪ physical) start height := by
  let E := ArrayBoundary.empty P movie scale
  have hIn : E.below start = ∅ := by simp [E, ArrayBoundary.empty, ArrayBoundary.below, arrayInputPrefix]
  have hOut : E.above start height = ∅ := by simp [E, ArrayBoundary.empty, ArrayBoundary.above, arrayOutputTail]
  have hEmpty : E.Fits exterior height := by simp [E, ArrayBoundary.Fits, ArrayBoundary.empty]
  have back : PositiveArrayStage exterior E E physical start height :=
    ⟨hEmpty, hEmpty, hPhysical, by simp [hIn, hOut], by simp [hIn, hOut],
      by simpa only [hIn, hOut, Finset.union_empty] using hFill⟩
  have all := S.spatialUnion back hDis hScale
  apply all.changeBoundaries
  · intro p hp
    exact ⟨(S.inputFits p hp).1, (S.inputFits p hp).2.trans Finset.subset_union_left⟩
  · intro p hp
    exact ⟨(S.outputFits p hp).1, (S.outputFits p hp).2.trans Finset.subset_union_left⟩
  · rw [ArrayBoundary.spatialUnion_below _ _ _ hScale, hIn, Finset.union_empty]
  · rw [ArrayBoundary.spatialUnion_above _ _ _ hScale, hOut, Finset.union_empty]

/-- Restore the whole ambient base after filling the stationary part
outside the machine room. -/
theorem inWholeBase {whole : Finset (Site 3)}
    (S : PositiveArrayStage base A B localPorts start height) (hScale : 0 < scale)
    (hSub : base ⊆ whole)
    (hPhysical : physical ⊆ extrudedRegion movie start height (whole \ base))
    (hFill : FiniteRegionTiling P (extrudedRegion movie start height (whole \ base) \ physical)) :
    PositiveArrayStage whole A B (localPorts ∪ physical) start height := by
  have hWhole : base ∪ (whole \ base) = whole := by rw [Finset.union_comm, Finset.sdiff_union_of_subset hSub]
  have h := S.extendBase hScale Finset.sdiff_disjoint.symm hPhysical hFill
  rwa [hWhole] at h

end ContinuousRectangleTilings.ProjectedArray.PositiveArrayStage

