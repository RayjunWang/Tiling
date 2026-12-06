import Theorems.RectangleTilingsParkedCollectorSpatialCatalogue
import Theorems.RectangleTilingsMachineEmitterUnaryGeometry

/-! Actual literal machine/cap outlets become collector sources after their
selected fixed parking. The normal interval is never relocated or resized;
a bounded original normal span gives the common late-far endpoint. -/

set_option autoImplicit false
set_option maxHeartbeats 4500000
noncomputable section
namespace ContinuousRectangleTilings
open scoped Classical

theorem FixedRunParking.collector_spatialCatalogue_of_bounded_normal
    {ι κ : Type} {M : ℕ+} {movie : Fin 4} {A : HalfOpenLatticeBox 3}
    {I : Finset ι} {source : ι → PeriodicMovieClip M movie} {J : Finset κ}
    {obstacle : κ → HalfOpenLatticeBox 3} {gap margin : ℕ}
    (R : FixedRunParking M movie A I source J obstacle gap margin)
    (cutoff minimum pad rawBound oldBound guard normalBound : ℕ)
    (hGap : guard ≤ gap) (hMargin : guard ≤ margin)
    (hPositive : ∀ p ∈ I, (source p).footprint.lower (source p).normal < (source p).footprint.upper (source p).normal)
    (hWidths : ∀ p ∈ I, ∀ j ≠ (source p).normal,
      ((max cutoff minimum : ℕ) : ℤ) ≤ (source p).footprint.upper j - (source p).footprint.lower j ∧
      (source p).footprint.upper j - (source p).footprint.lower j ≤ ((min rawBound oldBound : ℕ) : ℤ))
    (hWalls : ∀ p ∈ I,
      ((source p).footprint.lower (source p).normal = A.lower (source p).normal ∨
        ((max cutoff (pad + (M : ℕ)) : ℕ) : ℤ) ≤ (source p).footprint.lower (source p).normal - A.lower (source p).normal) ∧
      ((source p).footprint.upper (source p).normal = A.upper (source p).normal ∨
        ((max cutoff (pad + (M : ℕ)) : ℕ) : ℤ) ≤ A.upper (source p).normal - (source p).footprint.upper (source p).normal))
    (hBound : ∀ p ∈ I, (source p).footprint.upper (source p).normal -
      (source p).footprint.lower (source p).normal ≤ (normalBound : ℤ))
    (hAmbient : ∀ j, ((normalBound + guard + guard : ℕ) : ℤ) ≤ A.upper j - A.lower j) :
    CollectorSpatialCatalogue M movie A I R.parked J obstacle cutoff minimum pad rawBound oldBound guard :=
  R.collector_spatialCatalogue cutoff minimum pad rawBound oldBound guard hGap hMargin hPositive hWidths hWalls
    (R.parked_far_normal_of_bounded_source normalBound guard hBound hAmbient)

namespace ProjectedArray.LiteralMoviePorts

theorem fixedParking_collector_spatialCatalogue
    {M : ℕ+} {movie : Fin 4} {face : ℤ} {upper countBound : ℕ}
    {forward : Bool} {cells : Finset (Site 4)}
    (T : LiteralMoviePorts M movie face upper countBound forward cells)
    {κ : Type} (A : HalfOpenLatticeBox 3) (J : Finset κ) (obstacle : κ → HalfOpenLatticeBox 3)
    (gap margin : ℕ)
    (R : FixedRunParking M movie A Finset.univ T.orientedParkingClip J obstacle gap margin)
    (cutoff minimum pad rawBound oldBound guard normalBound sourceMinimum : ℕ)
    (hGap : guard ≤ gap) (hMargin : guard ≤ margin)
    (hFloor : max cutoff minimum ≤ sourceMinimum) (hUpper : upper ≤ min rawBound oldBound)
    (hWidths : ∀ p j, j ≠ T.normal p → (sourceMinimum : ℤ) ≤ (T.box p).upper j - (T.box p).lower j)
    (hWalls : ∀ p,
      ((T.orientedParkingClip p).footprint.lower (T.orientedParkingClip p).normal = A.lower (T.orientedParkingClip p).normal ∨
        ((max cutoff (pad + (M : ℕ)) : ℕ) : ℤ) ≤
          (T.orientedParkingClip p).footprint.lower (T.orientedParkingClip p).normal - A.lower (T.orientedParkingClip p).normal) ∧
      ((T.orientedParkingClip p).footprint.upper (T.orientedParkingClip p).normal = A.upper (T.orientedParkingClip p).normal ∨
        ((max cutoff (pad + (M : ℕ)) : ℕ) : ℤ) ≤
          A.upper (T.orientedParkingClip p).normal - (T.orientedParkingClip p).footprint.upper (T.orientedParkingClip p).normal))
    (hBound : ∀ p, (T.orientedParkingClip p).footprint.upper (T.orientedParkingClip p).normal -
      (T.orientedParkingClip p).footprint.lower (T.orientedParkingClip p).normal ≤ (normalBound : ℤ))
    (hAmbient : ∀ j, ((normalBound + guard + guard : ℕ) : ℤ) ≤ A.upper j - A.lower j) :
    CollectorSpatialCatalogue M movie A Finset.univ R.parked J obstacle cutoff minimum pad rawBound oldBound guard := by
  apply R.collector_spatialCatalogue_of_bounded_normal cutoff minimum pad rawBound oldBound guard normalBound
    hGap hMargin _ _ (fun p _ => hWalls p) (fun p _ => hBound p) hAmbient
  · intro p _
    have h := T.orientedParkingClip_normal_lower p
    have hm := Int.natCast_pos.mpr M.pos
    omega
  · intro p _ j hj
    exact ⟨(Int.ofNat_le.mpr hFloor).trans (T.orientedParkingClip_short_lower sourceMinimum hWidths p j hj),
      ((T.orientedParkingClip_transverse p j hj).2).trans (Int.ofNat_le.mpr hUpper)⟩

end ProjectedArray.LiteralMoviePorts
end ContinuousRectangleTilings
