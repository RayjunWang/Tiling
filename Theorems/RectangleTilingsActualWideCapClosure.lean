import Theorems.RectangleTilingsActualPreparedRightHalf
import Theorems.RectangleTilingsPreparedAttachedRightProgram

/-! The prepared proof reduces the last cap to a positive emitter with
the actual raw outlets and their verified transverse clearances. -/
set_option autoImplicit false
set_option maxHeartbeats 10000000
noncomputable section

namespace ContinuousRectangleTilings

open ProjectedArray
open ActualDirectionalMoviePlan

theorem TwoAxisCondition.hasContinuousTiling_four_of_wideCapEmission
    {P : Finset (Box 4)} (hP : TwoAxisCondition P) (hV : VolumeGCDOne P)
    (emit :
      ∀ (M : ℕ+) (hM : ∀ T ∈ P, ∀ j, (T j : ℕ) ∣ (M : ℕ))
        (U : ActualDirectionalMovieStartup P M (3 : Fin 4))
        (solver : ActualDirectionalHeldSolvers P M (3 : Fin 4) U.scale),
      (exists_rawCapOrdinaryAtlas_four hP (3 : Fin 4)).choose ≤ U.bridgeMinimum →
      (exists_rawCapOrdinaryAtlas_four hP (3 : Fin 4)).choose ≤ (M : ℕ) →
      ∀ {K B0 : ℕ}, U.early.minimum ≤ B0 →
      ∀ (L : ActualDirectionalMoviePlan U solver.requests K B0)
        {ι : Type} [DecidableEq ι] {A : HalfOpenLatticeBox 4} {I : Finset ι}
        {B : ι → HalfOpenLatticeBox 4} {kind : ι → DirectionalHoleKind (3 : Fin 4)} {top : ℕ}
        {S : ScheduledDirectionalMovie P A I B (3 : Fin 4) M kind U.floor.bottom top L.ScheduledLength
          (L.machine.schedule.gap K) K (L.machine.schedule.maxWidth K B0) (L.machine.schedule.expansion B0)
          U.early.oldSide U.early.oldCount}
        {W : ScheduledMovieRealization S} {clearance size : ℕ} (V : L.Prepared W 0 clearance size),
        V.CompilesAttachedWideEmission (exists_rawCapOrdinaryAtlas_four hP (3 : Fin 4)).choose) :
    HasContinuousTiling P := by
  apply hP.hasContinuousTiling_four_of_preparedRight hV
  apply TwoAxisCondition.compilesPreparedRight_of_attachedCaps
  intro M hM U solver hRegistry hBank hCut hPeriod _ K B0 hBound L ι inst A I B kind top S W clearance size V pack
  exact V.attachedCapProgramBuilder_of_wideEmission pack hP hM hRegistry hBank hPeriod L.cap_held_atlas_gap
    (emit M hM U solver hCut hPeriod hBound L V)

end ContinuousRectangleTilings
