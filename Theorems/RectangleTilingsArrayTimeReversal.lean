import Theorems.RectangleTilingsLiteralArrayStages
import Theorems.RectangleTilingsReflectedOuterCap
import Theorems.RectangleTilingsBoundaryReflection

/-! Reverse a positive literal array stage without moving any base anchor. -/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings.ProjectedArray

variable {P : Finset (Box 4)} {movie : Fin 4} {scale : ℕ} {base : Finset (Site 3)}

namespace ArrayBoundary

def timeReverse (A : ArrayBoundary P movie scale) (height : ℕ) : ArrayBoundary P movie scale := by
  classical
  exact { A with height := fun p => if p ∈ A.carriers then height - A.height p else 0 }

theorem timeReverse_height_of_mem (A : ArrayBoundary P movie scale) (height : ℕ)
    {p : ArrayCarrier P} (hp : p ∈ A.carriers) : (A.timeReverse height).height p = height - A.height p := by
  classical
  simp [timeReverse, hp]

@[simp] theorem timeReverse_empty (height : ℕ) :
    (ArrayBoundary.empty P movie scale).timeReverse height = ArrayBoundary.empty P movie scale := by
  classical
  simp [timeReverse, ArrayBoundary.empty]

theorem Fits.timeReverse {A : ArrayBoundary P movie scale} {height : ℕ} (hA : A.Fits base height) :
    (A.timeReverse height).Fits base height := by
  intro p hp
  change p ∈ A.carriers at hp
  refine ⟨?_, (hA p hp).2⟩
  rw [A.timeReverse_height_of_mem height hp]
  exact Nat.sub_le _ _

theorem timeReverse_below (A : ArrayBoundary P movie scale) (start : ℤ) (height : ℕ)
    (hFit : ∀ p ∈ A.carriers, A.height p ≤ height) :
    (A.timeReverse height).below start = reflectRegion movie (start + start + (height : ℤ)) (A.above start height) := by
  unfold ArrayBoundary.below ArrayBoundary.above arrayInputPrefix arrayOutputTail
  rw [reflectRegion_biUnion]
  apply Finset.biUnion_congr rfl
  intro p hp
  rw [reflectRegion_movie_extruded]
  have hEnd : start + start + (height : ℤ) - (start + (A.height p : ℤ) + ((height - A.height p : ℕ) : ℤ)) = start := by
    rw [Nat.cast_sub (hFit p hp)]
    ring
  change extrudedRegion movie start ((A.timeReverse height).height p) _ =
    extrudedRegion movie (start + start + (height : ℤ) -
      (start + (A.height p : ℤ) + ((height - A.height p : ℕ) : ℤ))) (height - A.height p) _
  rw [A.timeReverse_height_of_mem height hp, hEnd]
  rfl

theorem timeReverse_above (A : ArrayBoundary P movie scale) (start : ℤ) (height : ℕ)
    (hFit : ∀ p ∈ A.carriers, A.height p ≤ height) :
    (A.timeReverse height).above start height = reflectRegion movie (start + start + (height : ℤ)) (A.below start) := by
  unfold ArrayBoundary.below ArrayBoundary.above arrayInputPrefix arrayOutputTail
  rw [reflectRegion_biUnion]
  apply Finset.biUnion_congr rfl
  intro p hp
  rw [reflectRegion_movie_extruded]
  have hEnd : start + ((height - A.height p : ℕ) : ℤ) =
      start + start + (height : ℤ) - (start + (A.height p : ℤ)) := by
    rw [Nat.cast_sub (hFit p hp)]
    ring
  change extrudedRegion movie (start + ((A.timeReverse height).height p : ℤ))
      (height - (A.timeReverse height).height p) _ =
    extrudedRegion movie (start + start + (height : ℤ) - (start + (A.height p : ℤ))) (A.height p) _
  rw [A.timeReverse_height_of_mem height hp, Nat.sub_sub_self (hFit p hp), hEnd]
  rfl

end ArrayBoundary

namespace PositiveArrayStage

/-- Running a positively tiled array stage backward complements each
height and preserves every literal base anchor. -/
theorem timeReverse {A B : ArrayBoundary P movie scale} {reserve : Finset (Site 4)} {start : ℤ} {height : ℕ}
    (h : PositiveArrayStage base A B reserve start height) :
    PositiveArrayStage base (B.timeReverse height) (A.timeReverse height)
      (reflectRegion movie (start + start + (height : ℤ)) reserve) start height := by
  let c := start + start + (height : ℤ)
  have hBase : reflectRegion movie c (extrudedRegion movie start height base) =
      extrudedRegion movie start height base := by
    rw [reflectRegion_movie_extruded]
    congr 1
    dsimp [c]
    ring
  have hA := A.timeReverse_above start height (fun p hp => (h.inputFits p hp).1)
  have hB := B.timeReverse_below start height (fun p hp => (h.outputFits p hp).1)
  change (A.timeReverse height).above start height = reflectRegion movie c (A.below start) at hA
  change (B.timeReverse height).below start = reflectRegion movie c (B.above start height) at hB
  refine ⟨h.outputFits.timeReverse, h.inputFits.timeReverse, ?_, ?_, ?_, ?_⟩
  · rw [← hBase]
    exact reflectRegion_subset movie c h.reserveSubset
  · rw [hA, hB]
    exact reflectRegion_disjoint movie c h.boundaryDisjoint.symm
  · rw [hA, hB, ← reflectRegion_union, Finset.union_comm]
    exact reflectRegion_disjoint movie c h.reserveDisjoint
  · have ht := h.positive.reflect movie c
    rw [reflectRegion_sdiff, hBase, reflectRegion_union, reflectRegion_union, ← hA, ← hB] at ht
    rwa [Finset.union_comm ((A.timeReverse height).above start height)] at ht

end PositiveArrayStage
end ContinuousRectangleTilings.ProjectedArray

