import Theorems.RectangleTilingsUniformProtectedCollaredCap
import Theorems.RectangleTilingsLiteralOuterCapStages

/-! Place the compiled inward cap on its actual array boundary. -/

set_option autoImplicit false
set_option maxHeartbeats 2450000
noncomputable section

namespace ContinuousRectangleTilings.ProjectedArray

variable {P : Finset (Box 4)} {movie : Fin 4} {scale : ℕ}

/-- The final cap retains the supplied array boundary and its literal anchors. -/
theorem PositiveArrayStage.final_of_compiledBoundary
    (A : ArrayBoundary P movie scale) (base physical : Finset (Site 3))
    (start : ℤ) (height : ℕ) (ports : Finset (Site 4))
    (hFit : A.Fits base height) (hPhysical : physical ⊆ base)
    (hDis : Disjoint (A.below start) ports)
    (hSub : A.below start ∪ ports ⊆ extrudedRegion movie start height (base \ physical))
    (hFill : FiniteRegionTiling P
      (extrudedRegion movie start height (base \ physical) \ (A.below start ∪ ports))) :
    PositiveArrayStage base A (ArrayBoundary.empty P movie scale)
      (extrudedRegion movie start height physical ∪ ports) start height := by
  let full := extrudedRegion movie start height base
  let raw := extrudedRegion movie start height physical
  let body := extrudedRegion movie start height (base \ physical)
  have hBody : body = full \ raw := extrudedRegion_sdiff_set movie start height base physical
  have hR : raw ⊆ full := by
    intro u hu
    obtain ⟨hl, hh, hv⟩ := (mem_extrudedRegion _ _ _ _ _).mp hu
    exact (mem_extrudedRegion _ _ _ _ _).mpr ⟨hl, hh, hPhysical hv⟩
  have hA : A.below start ⊆ body := Finset.subset_union_left.trans hSub
  have hP : ports ⊆ body := Finset.subset_union_right.trans hSub
  have hEnd : (ArrayBoundary.empty P movie scale).above start height = ∅ := by
    simp [ArrayBoundary.above, ArrayBoundary.empty, arrayOutputTail]
  refine ⟨hFit, by simp [ArrayBoundary.Fits, ArrayBoundary.empty], ?_, ?_, ?_, ?_⟩
  · rw [hBody] at hP
    exact Finset.union_subset hR (hP.trans Finset.sdiff_subset)
  · rw [hEnd]
    exact Finset.disjoint_empty_right _
  · rw [hEnd, Finset.union_empty, hBody] at *
    exact Finset.disjoint_union_left.mpr ⟨Finset.sdiff_disjoint.symm.mono_right hA, hDis.symm⟩
  · rw [hEnd, Finset.union_empty]
    have he : full \ ((raw ∪ ports) ∪ A.below start) = body \ (A.below start ∪ ports) := by
      rw [hBody]
      ext u
      simp only [Finset.mem_sdiff, Finset.mem_union]
      tauto
    rw [he]
    exact hFill

namespace LiteralMoviePorts

variable {M : ℕ+} {face : ℤ} {upper bound : ℕ} {U : Finset (Site 4)}

theorem reflect_footprint
    (S : LiteralMoviePorts M movie face upper bound true U) (center : ℤ) (p : Fin S.count) :
    (S.reflect center).footprint p = S.footprint p := by
  apply HalfOpenLatticeBox.ext <;> funext j
  · change ((S.box p).reflect movie center).lower (movie.succAbove j) = (S.box p).lower (movie.succAbove j)
    simp only [HalfOpenLatticeBox.reflect, Function.update_of_ne (Fin.succAbove_ne _ _)]
  · change ((S.box p).reflect movie center).upper (movie.succAbove j) = (S.box p).upper (movie.succAbove j)
    simp only [HalfOpenLatticeBox.reflect, Function.update_of_ne (Fin.succAbove_ne _ _)]

end LiteralMoviePorts

end ContinuousRectangleTilings.ProjectedArray
