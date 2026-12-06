import Theorems.RectangleTilingsPreparedPositiveOutwardCap
import Theorems.RectangleTilingsPreparedAttachedRightProgram

/-! Read the checked wide cap geometry in the exact source indexing
required by the attached ordinary birth and mixed parking stage. -/
set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings.ActualDirectionalMoviePlan.Prepared

open ProjectedArray

variable {P : Finset (Box 4)} {M : ℕ+} {movie : Fin 4}
  {U : ActualDirectionalMovieStartup P M movie} {K B0 : ℕ}
  {solver : ActualDirectionalHeldSolvers P M movie U.scale} {L : ActualDirectionalMoviePlan U solver.requests K B0}
  {ι : Type} [DecidableEq ι] {A : HalfOpenLatticeBox 4} {I : Finset ι}
  {B : ι → HalfOpenLatticeBox 4} {kind : ι → DirectionalHoleKind movie} {top : ℕ}
  {S : ScheduledDirectionalMovie P A I B movie M kind U.floor.bottom top L.ScheduledLength
    (L.machine.schedule.gap K) K (L.machine.schedule.maxWidth K B0) (L.machine.schedule.expansion B0)
    U.early.oldSide U.early.oldCount}
  {W : ScheduledMovieRealization S} {clearance size : ℕ}
  (V : L.Prepared W 0 clearance size)

theorem PositiveOutwardCap.toAttachedWideEmission {T : UpperCapRecodingWindow S} {rawMinimum : ℕ}
    (F : V.PositiveOutwardCap T (some (firstAttachedIndex K))) (hMin : rawMinimum ≤ U.bridgeMinimum) :
    Nonempty (V.AttachedWideEmission T rawMinimum) := by
  obtain ⟨E, ⟨G⟩⟩ := F.toEmission V
  exact ⟨⟨E, G.helper, E.sourceRawRod V hMin, G.helper_clear, G.pair, G.bank⟩⟩

end ContinuousRectangleTilings.ActualDirectionalMoviePlan.Prepared
