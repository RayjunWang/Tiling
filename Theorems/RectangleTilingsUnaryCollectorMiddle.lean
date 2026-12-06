import Theorems.RectangleTilingsWholeSplitMachineStage
import Theorems.RectangleTilingsMachineUnaryCollectorTiming
import Theorems.RectangleTilingsArrayUpdateMovieExterior

/-! Join the two unary collars and the exact collector while applying
the selected updates only in the original machine array columns. -/

set_option autoImplicit false
set_option maxHeartbeats 4900000
noncomputable section

namespace ContinuousRectangleTilings.ProjectedArray.FixedOutsideSplitArrayMachine

open scoped Classical

theorem compose_unaryCollector_middle {P : Finset (Box 4)} {M : ℕ+} {movie : Fin 4} {scale : ℕ}
    {room : HalfOpenLatticeBox 3} {L R : ArrayBoundary P movie scale}
    {start : ℤ} {H middle collar center : ℕ}
    (X : FixedOutsideSplitArrayMachine P M movie scale room L R start H middle)
    (T : MachineRecodingTiming M start H middle collar center)
    (base : Finset (Site 3)) (world : Finset (Site 4))
    (hM : ∀ V ∈ P, (V movie : ℕ) ∣ (M : ℕ)) (hPeriod : (M : ℕ) ∣ middle)
    (hSupport : X.parts.middleInput.footprintSupport ⊆ base)
    (hTrack : Disjoint world (extrudedRegion movie (start + (H : ℤ)) middle X.parts.middleInput.footprintSupport))
    (hFit : ∀ p ∈ X.parts.middleInput.carriers, X.parts.middleInput.height p +
      ArrayBoundary.incrementSelected (movie := movie) X.parts.updated p ≤ middle) :
    let U := X.parts.middleInput
    let free := base \ U.footprintSupport
    FiniteRegionTiling P (extrudedRegion movie T.left.lower T.left.width free \ world) →
    FiniteRegionTiling P (extrudedRegion movie T.left.upper center free \ world) →
    FiniteRegionTiling P (extrudedRegion movie T.right.lower T.right.width free \ world) →
    PositiveArrayStage base U (U.upwardBy (ArrayBoundary.incrementSelected (movie := movie) X.parts.updated))
      (world ∩ extrudedRegion movie (start + (H : ℤ)) middle base) (start + (H : ℤ)) middle := by
  intro U free hLeft hCenter hRight
  let left := extrudedRegion movie T.left.lower T.left.width free
  let central := extrudedRegion movie T.left.upper center free
  let right := extrudedRegion movie T.right.lower T.right.width free
  have hCenterStart : T.left.lower + (T.left.width : ℤ) = T.left.upper := by rw [T.left.width_cast]; ring
  have hRightStart : T.left.lower + ((T.left.width + center : ℕ) : ℤ) = T.right.lower := by
    rw [Nat.cast_add, ← add_assoc, hCenterStart, T.right_lower]
  obtain ⟨hLCdis, hLC⟩ := extrudedRegion_append movie free T.left.lower T.left.width center
  rw [hCenterStart] at hLCdis hLC
  obtain ⟨hRdis, hRC⟩ := extrudedRegion_append movie free T.left.lower (T.left.width + center) T.right.width
  rw [hRightStart] at hRdis hRC
  have hLR : Disjoint (left ∪ central) right := by
    change Disjoint (extrudedRegion movie T.left.lower T.left.width free ∪
      extrudedRegion movie T.left.upper center free) _
    rw [hLC]
    exact hRdis
  have hUnion : (left ∪ central) ∪ right = extrudedRegion movie (start + (H : ℤ)) middle free := by
    change (extrudedRegion movie T.left.lower T.left.width free ∪
      extrudedRegion movie T.left.upper center free) ∪ _ = _
    rw [hLC, hRC, T.total, T.left_lower]
  have hTile : FiniteRegionTiling P (extrudedRegion movie (start + (H : ℤ)) middle free \ world) := by
    rw [← hUnion, Finset.union_sdiff_distrib, Finset.union_sdiff_distrib]
    exact (hLeft.union hCenter (hLCdis.mono Finset.sdiff_subset Finset.sdiff_subset)).union hRight
      (hLR.mono (Finset.union_subset_union Finset.sdiff_subset Finset.sdiff_subset) Finset.sdiff_subset)
  apply U.upwardWithMovieExterior_positive (ArrayBoundary.incrementSelected (movie := movie) X.parts.updated)
    (M : ℕ) middle _ base _ hM hPeriod hFit
  · intro p _
    by_cases hp : p ∈ X.parts.updated <;> simp [ArrayBoundary.incrementSelected, hp]
  · exact hSupport
  · exact Finset.inter_subset_right
  · exact hTrack.mono_left Finset.inter_subset_left
  · have readback :
        extrudedRegion movie (start + (H : ℤ)) middle base \
          ((world ∩ extrudedRegion movie (start + (H : ℤ)) middle base) ∪
            extrudedRegion movie (start + (H : ℤ)) middle U.footprintSupport) =
        extrudedRegion movie (start + (H : ℤ)) middle free \ world := by
      ext u
      simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_inter, mem_extrudedRegion, free]
      tauto
    exact readback.symm ▸ hTile

end ContinuousRectangleTilings.ProjectedArray.FixedOutsideSplitArrayMachine
