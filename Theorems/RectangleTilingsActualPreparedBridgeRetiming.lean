import Theorems.RectangleTilingsActualDirectionalPrepared
import Theorems.RectangleTilingsActualOutsideRightRetiming

/-! The two outer histories use the same genuine bridge solver and the
actual centre chronology supplied by the prepared movie. -/

set_option autoImplicit false
set_option maxHeartbeats 8500000
noncomputable section

namespace ContinuousRectangleTilings.ActualDirectionalMoviePlan.Prepared

open ProjectedArray StraightMovieBridge

variable {P : Finset (Box 4)} {M : ℕ+} {movie : Fin 4}
  {U : ActualDirectionalMovieStartup P M movie} {R : ActualDirectionalPlanRequests} {K B0 : ℕ}
  {L : ActualDirectionalMoviePlan U R K B0}
  {ι : Type} [DecidableEq ι] {A : HalfOpenLatticeBox 4} {I : Finset ι}
  {B : ι → HalfOpenLatticeBox 4} {kind : ι → DirectionalHoleKind movie} {top : ℕ}
  {S : ScheduledDirectionalMovie P A I B movie M kind U.floor.bottom top L.ScheduledLength
    (L.machine.schedule.gap K) K (L.machine.schedule.maxWidth K B0) (L.machine.schedule.expansion B0)
    U.early.oldSide U.early.oldCount}
  {W : ScheduledMovieRealization S} {phase : Site 3} {clearance size : ℕ}
  (V : L.Prepared W phase clearance size)

theorem leftRetiming
    (tile : ∀ X : StraightMovieBridge M movie,
      (∀ j ≠ X.outgoing.normal, (U.bridgeMinimum : ℤ) ≤
        X.outgoing.footprint.upper j - X.outgoing.footprint.lower j) → FiniteRegionTiling P X.cells) :
    LeftOutsideRetiming P M movie V.center S.time.lo (max U.cutoff U.machine.terminalWidth) :=
  LeftOutsideRetiming.of_positive tile V.center S.time.lo V.center_count V.center_left
    (U.bridge_terminal.trans (le_max_right _ _))

theorem rightRetiming
    (tile : ∀ X : StraightMovieBridge M movie,
      (∀ j ≠ X.outgoing.normal, (U.bridgeMinimum : ℤ) ≤
        X.outgoing.footprint.upper j - X.outgoing.footprint.lower j) → FiniteRegionTiling P X.cells) :
    RightOutsideRetiming P M movie V.center (-S.outsideStart) (max U.cutoff U.machine.terminalWidth) := by
  refine RightOutsideRetiming.of_positive (P := P) (movie := movie) (transverse := max U.cutoff U.machine.terminalWidth)
    ?_ V.center (-S.outsideStart) V.center_count V.center_right V.center_right_phase
  intro X hWide
  have h := Int.ofNat_le.mpr (U.bridge_terminal.trans (le_max_right U.cutoff _))
  exact tile X (fun j hj => h.trans (hWide j hj))

theorem terminal_width_le_center_cell {width : ℕ}
    (hWidth : width ≤ U.machine.terminalWidth + (M : ℕ)) (k : ℕ) (hk : k < V.center.count) :
    width ≤ (V.center.cell k).width :=
  hWidth.trans ((le_max_right _ _).trans (V.center_width k hk))

end ContinuousRectangleTilings.ActualDirectionalMoviePlan.Prepared