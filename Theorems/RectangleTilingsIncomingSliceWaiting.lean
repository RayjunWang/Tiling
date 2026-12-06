import Theorems.RectangleTilingsOutgoingSliceWaiting
import Theorems.RectangleTilingsReflectedActualUniformEventInputs

/-! A true positive incoming stage supplies the seed for a periodic
wait on its lower side.  Both boundary heights are individual; the
only width requirement is the literal strict positivity needed for the
first lattice slice to see every incoming carrier and no outgoing one.
-/

set_option autoImplicit false
set_option maxHeartbeats 6500000
noncomputable section

namespace ContinuousRectangleTilings.ProjectedArray.PositiveArrayStage

theorem incomingSlice_positive
    {P : Finset (Box 4)} {movie : Fin 4} {scale : ℕ}
    {base : Finset (Site 3)} {input output : ArrayBoundary P movie scale}
    {reserve : Finset (Site 4)} {start : ℤ} {height : ℕ}
    (H : PositiveArrayStage base input output reserve start height)
    (hHeight : 0 < height)
    (hInput : ∀ p ∈ input.carriers, 0 < input.height p)
    (hOutput : ∀ p ∈ output.carriers, 0 < output.height p)
    (physical : Finset (Site 3)) (hReserve : projectedRegionSlice movie start reserve = physical) :
    physical ⊆ base ∧ input.footprintSupport ⊆ base \ physical ∧
      FiniteRegionTiling (deleteAxisPalette P movie) (base \ (physical ∪ input.footprintSupport)) := by
  have HR := H.reflect 0
  have hI : ∀ p ∈ (output.reflectHeight height).carriers, (output.reflectHeight height).height p < height := by
    intro p hp
    exact Nat.sub_lt hHeight (hOutput p hp)
  have hO : ∀ p ∈ (input.reflectHeight height).carriers, (input.reflectHeight height).height p < height := by
    intro p hp
    exact Nat.sub_lt (by omega) (hInput p hp)
  have hs : projectedRegionSlice movie (0 - (start + (height : ℤ)) + (height : ℤ) - 1)
      (reflectRegion movie 0 reserve) = physical := by
    rw [projectedRegionSlice_reflect_movie]
    have he : 0 - 1 - (0 - (start + (height : ℤ)) + (height : ℤ) - 1) = start := by ring
    rw [he]
    exact hReserve
  exact HR.outgoingSlice_positive hHeight hI hO physical hs

end ContinuousRectangleTilings.ProjectedArray.PositiveArrayStage
