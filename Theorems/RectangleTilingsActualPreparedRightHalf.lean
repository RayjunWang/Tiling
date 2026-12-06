import Theorems.RectangleTilingsActualFourDimensionalClosure
import Theorems.RectangleTilingsBackwardOrdinaryEventExecution

/-! With ordinary stages compiled on both sides, the only separate
initial stage is the attached cap, which consumes the first right cell. -/
set_option autoImplicit false
set_option maxHeartbeats 9000000
noncomputable section

namespace ContinuousRectangleTilings

open ProjectedArray
open ActualDirectionalMoviePlan

def TwoAxisCondition.CompilesPreparedAttachedCaps {P : Finset (Box 4)}
    (hP : TwoAxisCondition P) (movie : Fin 4) : Prop :=
  ∀ (M : ℕ+) (hM : ∀ T ∈ P, ∀ j, (T j : ℕ) ∣ (M : ℕ))
    (U : ActualDirectionalMovieStartup P M movie)
    (solver : ActualDirectionalHeldSolvers P M movie U.scale),
    (Prepared.exists_actualOrdinaryBirth_of_atlases_four hP movie).choose = U.registryMinimum →
    (PriorBankStock.exists_uniform_ordinaryAtlas_from_prior_three hP movie).choose = U.bankMinimum →
    (exists_rawCapOrdinaryAtlas_four hP movie).choose ≤ U.bridgeMinimum →
    (exists_rawCapOrdinaryAtlas_four hP movie).choose ≤ (M : ℕ) →
    (∀ X : StraightMovieBridge M movie,
      (∀ j ≠ X.outgoing.normal, (U.bridgeMinimum : ℤ) ≤ X.outgoing.footprint.upper j - X.outgoing.footprint.lower j) →
        FiniteRegionTiling P X.cells) →
    ∀ {K B0 : ℕ}, U.early.minimum ≤ B0 →
    ∀ (L : ActualDirectionalMoviePlan U solver.requests K B0)
      {ι : Type} [DecidableEq ι] {A : HalfOpenLatticeBox 4} {I : Finset ι}
      {B : ι → HalfOpenLatticeBox 4} {kind : ι → DirectionalHoleKind movie} {top : ℕ}
      {S : ScheduledDirectionalMovie P A I B movie M kind U.floor.bottom top L.ScheduledLength
        (L.machine.schedule.gap K) K (L.machine.schedule.maxWidth K B0) (L.machine.schedule.expansion B0)
        U.early.oldSide U.early.oldCount}
      {W : ScheduledMovieRealization S} {clearance size : ℕ}
      (V : L.Prepared W 0 clearance size) (pack : InwardRunPackets (W := W) (L := L)),
      Prepared.AttachedCapProgramBuilder V pack

theorem TwoAxisCondition.compilesPreparedRight_of_attachedCaps {P : Finset (Box 4)}
    {hP : TwoAxisCondition P} {movie : Fin 4} (attached : hP.CompilesPreparedAttachedCaps movie) :
    hP.CompilesPreparedRight movie := by
  intro M hM U solver hRegistry hBank hCut hPeriod tile K B0 hBound L ι inst A I B kind top S W clearance size V pack
  exact V.producesRight_of_capBranches pack hP hM tile
    (attached M hM U solver hRegistry hBank hCut hPeriod tile hBound L V pack)
    (fun Z => Prepared.backwardOrdinaryCellBuilder_of_actualStock Z hP hM hRegistry.symm hBank.symm tile)

end ContinuousRectangleTilings
