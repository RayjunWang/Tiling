import Theorems.RectangleTilingsExactGuardedArrayMachine
import Theorems.RectangleTilingsMachineStationaryExterior
import Theorems.RectangleTilingsArrayUpdateMovieExterior

/-! Install a whole positive collector exterior between the original
emitting ends and carry out each original update in its own track. -/

set_option autoImplicit false
set_option maxHeartbeats 2700000

namespace ContinuousRectangleTilings.ProjectedArray.FixedOutsideSplitArrayMachine

variable {P : Finset (Box 4)} {M : ℕ+} {movie : Fin 4} {scale : ℕ}
  {room : HalfOpenLatticeBox 3} {input output : ArrayBoundary P movie scale}
  {start : ℤ} {H mid : ℕ}

theorem positive_with_whole_processor
    (X : FixedOutsideSplitArrayMachine P M movie scale room input output start H mid)
    (base : Finset (Site 3)) (left middle right : Finset (Site 4))
    (hM : ∀ R ∈ P, (R movie : ℕ) ∣ (M : ℕ))
    (hH : (M : ℕ) ∣ H) (hMiddle : (M : ℕ) ∣ mid) (hBase : room.finsetCells ⊆ base)
    (hLeft : left ⊆ extrudedRegion movie start H (base \ room.finsetCells))
    (hBirth : FiniteRegionTiling P (extrudedRegion movie start H (base \ room.finsetCells) \ left))
    (hRight : right ⊆ extrudedRegion movie (start + ((H + mid : ℕ) : ℤ)) H (base \ room.finsetCells))
    (hDeath : FiniteRegionTiling P
      (extrudedRegion movie (start + ((H + mid : ℕ) : ℤ)) H (base \ room.finsetCells) \ right))
    (hReserve : middle ⊆ extrudedRegion movie (start + (H : ℤ)) mid base)
    (hApart : Disjoint middle (extrudedRegion movie (start + (H : ℤ)) mid X.parts.middleInput.footprintSupport))
    (hFill : FiniteRegionTiling P (extrudedRegion movie (start + (H : ℤ)) mid base \
      (middle ∪ extrudedRegion movie (start + (H : ℤ)) mid X.parts.middleInput.footprintSupport))) :
    PositiveArrayStage base X.input X.output (((X.forward ∪ left) ∪ middle) ∪ (X.backward ∪ right))
      start (H + mid + H) := by
  let U := X.parts.middleInput
  let inc := ArrayBoundary.incrementSelected (movie := movie) X.parts.updated
  have hFit (p : ArrayCarrier P) (hp : p ∈ U.carriers) : U.height p + inc p ≤ mid :=
    (X.parts.ordinaryMiddle.outputFits p hp).1
  have hInc (p : ArrayCarrier P) (_ : p ∈ U.carriers) : (p.1.val movie : ℕ) ∣ inc p := by
    by_cases he : p ∈ X.parts.updated
    · simp [inc, ArrayBoundary.incrementSelected, he]
    · simp [inc, ArrayBoundary.incrementSelected, he]
  have hU : U.footprintSupport ⊆ base := by
    intro x hx
    obtain ⟨p, hp, hx⟩ := Finset.mem_biUnion.mp hx
    exact hBase ((X.parts.ordinaryMiddle.inputFits p hp).2 hx)
  have stage := U.upwardWithMovieExterior_positive inc M mid (start + (H : ℤ)) base middle hM hMiddle
    hFit hInc hU hReserve hApart hFill
  have birth := X.parts.birthStage.extend_to_exterior hBase hLeft hBirth
  have death := X.parts.deathStage.extend_to_exterior hBase hRight hDeath
  rw [← X.parts.output_eq]
  exact birth.append_parallelMovie stage death hM hH hMiddle X.parts.birthJoin X.parts.deathJoin

end ContinuousRectangleTilings.ProjectedArray.FixedOutsideSplitArrayMachine

