import Theorems.RectangleTilingsParkedPhaseTerminalGeometry
import Theorems.RectangleTilingsActualPhaseFrameGuards
import Theorems.RectangleTilingsFixedRunParkingReadiness

/-! Actual unary parking preserves both the early fragment width bound
and its protected lateral margins. On a common active normal slice the
real physical separation becomes exactly the target solver's lateral
separation; it does not create a larger guard than the parking chose. -/

set_option autoImplicit false
set_option maxHeartbeats 4500000
noncomputable section

namespace ContinuousRectangleTilings
open scoped Classical

namespace FixedRunParking

theorem parkedTerminal_phaseBox_geometry {ι κ : Type} {M : ℕ+} {movie : Fin 4}
    {ambient : HalfOpenLatticeBox 3} {I : Finset ι} {source : ι → PeriodicMovieClip M movie}
    {J : Finset κ} {obstacle : κ → HalfOpenLatticeBox 3} {gap margin : ℕ}
    (R : FixedRunParking M movie ambient I source J obstacle gap margin) (p : ι) (hp : p ∈ I)
    (X : PeriodicMovieClip M movie) (hFoot : X.footprint = (R.parked p).footprint)
    (hNormal : X.normal = (source p).normal)
    (time : ℤ) (height minimum bound : ℕ) (upper : Bool)
    (hTime : time ≤ X.start ∧ X.start + (X.width : ℤ) ≤ time + (height : ℤ))
    (hFace : if upper then X.start + (X.width : ℤ) = time + (height : ℤ) else X.start = time)
    (hMovie : minimum ≤ X.width ∧ X.width ≤ bound)
    (hWidth : ∀ j ≠ (source p).normal, (minimum : ℤ) ≤ (source p).footprint.upper j - (source p).footprint.lower j ∧
      (source p).footprint.upper j - (source p).footprint.lower j ≤ (bound : ℤ)) :
    let e := phaseMovieFirstEquiv movie X.normal
    let base := (projectedLatticeBox (extrudedBox movie time height ambient) X.axis).reindex e
    let old := (projectedLatticeBox X.box X.axis).reindex e
    old.IsNestedIn base ∧ (if upper then old.upper 0 = base.upper 0 else old.lower 0 = base.lower 0) ∧
    (∀ j, (minimum : ℤ) ≤ old.upper j - old.lower j ∧ old.upper j - old.lower j ≤ (bound : ℤ)) ∧
    (∀ j : Fin 2, base.lower j.succ + (margin : ℤ) ≤ old.lower j.succ ∧
      old.upper j.succ + (margin : ℤ) ≤ base.upper j.succ) := by
  have hNest : X.footprint.IsNestedIn ambient := hFoot.symm ▸ R.nested p hp
  have hWidth' (j : Fin 3) (hj : j ≠ X.normal) :
      (minimum : ℤ) ≤ X.footprint.upper j - X.footprint.lower j ∧
      X.footprint.upper j - X.footprint.lower j ≤ (bound : ℤ) := by
    rw [hFoot, R.parked_width]
    exact hWidth j (hNormal ▸ hj)
  have hMargin (j : Fin 3) (hj : j ≠ X.normal) :
      ambient.lower j + (margin : ℤ) ≤ X.footprint.lower j ∧
      X.footprint.upper j + (margin : ℤ) ≤ ambient.upper j := by
    rw [hFoot]
    exact R.transverse_margin p hp j (hNormal ▸ hj)
  exact X.parkedPhaseBox_geometry ambient time height minimum bound margin upper hNest hTime hFace hMovie hWidth' hMargin

end FixedRunParking

theorem PeriodicMovieClip.parkedPhaseTailSeparated {M : ℕ+} {movie : Fin 4}
    (X Y : PeriodicMovieClip M movie) (axis : Fin 3) (gap : ℤ)
    (hX : X.normal = axis) (hY : Y.normal = axis) (hGap : 0 ≤ gap)
    (hSep : X.footprint.SeparatedBy Y.footprint gap) (z : ℤ)
    (hActiveX : X.normalStart ≤ z ∧ z < X.normalStart + (X.normalLength : ℤ))
    (hActiveY : Y.normalStart ≤ z ∧ z < Y.normalStart + (Y.normalLength : ℤ)) :
    let e := phaseMovieFirstEquiv movie axis
    (tailLatticeBox ((projectedLatticeBox X.box (movie.succAbove axis)).reindex e)).SeparatedBy
      (tailLatticeBox ((projectedLatticeBox Y.box (movie.succAbove axis)).reindex e)) gap := by
  intro e
  have hAx : X.footprint.lower axis ≤ z ∧ z < X.footprint.upper axis := by
    rw [X.normalLength_cast, add_sub_cancel, PeriodicMovieClip.normalStart, hX] at hActiveX
    exact hActiveX
  have hAy : Y.footprint.lower axis ≤ z ∧ z < Y.footprint.upper axis := by
    rw [Y.normalLength_cast, add_sub_cancel, PeriodicMovieClip.normalStart, hY] at hActiveY
    exact hActiveY
  have h := hSep.phaseLateral_of_common_axis hGap z hAx hAy
    (phaseLateralEquiv movie axis e (phaseMovieFirstEquiv_spec movie axis))
  rw [PeriodicMovieClip.box, phaseLateralBox_eq_stationary_tail,
    PeriodicMovieClip.box, phaseLateralBox_eq_stationary_tail]
  exact h

end ContinuousRectangleTilings
