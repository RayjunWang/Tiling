import Theorems.RectangleTilingsPreparedRightCapProgram
import Theorems.RectangleTilingsActualStandaloneCapPrefix

/-! Install the standalone cap as the zeroth (unconsumed) right prefix
on the selected backward event clock. -/
set_option autoImplicit false
set_option maxHeartbeats 19000000
noncomputable section

namespace ContinuousRectangleTilings.ActualDirectionalMoviePlan.Prepared.StandaloneCap

open ProjectedArray ScheduledMovieRealization StraightMovieBridge
open scoped Classical

variable {P : Finset (Box 4)} {M : ℕ+} {movie : Fin 4}
  {U : ActualDirectionalMovieStartup P M movie} {R : ActualDirectionalPlanRequests} {K B0 : ℕ}
  {L : ActualDirectionalMoviePlan U R K B0}
  {ι : Type} [DecidableEq ι] {A : HalfOpenLatticeBox 4} {I : Finset ι}
  {B : ι → HalfOpenLatticeBox 4} {kind : ι → DirectionalHoleKind movie} {top : ℕ}
  {S : ScheduledDirectionalMovie P A I B movie M kind U.floor.bottom top L.ScheduledLength
    (L.machine.schedule.gap K) K (L.machine.schedule.maxWidth K B0) (L.machine.schedule.expansion B0)
    U.early.oldSide U.early.oldCount}
  {W : ScheduledMovieRealization S} {phase : Site 3} {clearance size : ℕ}
  {V : L.Prepared W phase clearance size} {T : UpperCapRecodingWindow S} {E : V.CapEmission T none}
  (Z : V.StandaloneCap E)

def rightProgram (pack : InwardRunPackets (W := W) (L := L)) (F : S.BackwardEventChronology)
    (hP : TwoAxisCondition P) (hM : ∀ Q ∈ P, ∀ j, (Q j : ℕ) ∣ (M : ℕ))
    (hGap : L.ordinary.arrayGap ≤ L.cap.arrayGap) :
    V.RightCapProgram pack F 0 (Nat.zero_le _) Z.Key := by
  let D := Z.ledger hP hM
  let L0 : W.StableRightCapLedger V.bank (F.timeline.cut 0) Z.Key U.cutoff U.machine.terminalWidth
      U.machine.phasePad U.machine.rawBound L.machine.budget.numerics.sourceGuard U.machine.rodMinimum
      U.machine.clearance U.machine.exteriorMinimum ∅ :=
    { D with original_time := fun p => ⟨(D.original_time p).1, F.timeline.origin.symm ▸ (D.original_time p).2⟩ }
  have hPark := Z.inwardHandoff hM
  have hDisjoint (p : E.Key) (q : Fin (F.timeline.drop 0 (Nat.zero_le _)).count × Fin (backwardPorts (L := L))) :
      E.bankKey p ≠ backwardTailAddress F 0 (Nat.zero_le _) q := by
    intro h
    have hh := Sum.inr.inj h
    exact Sum.inr_ne_inl hh
  refine {
    cap := E.initialArray
    initial := E.initialArray
    state := E.initialState L.ordinary.arrayGap (2 * K) L.D.ordinary.arrayBound hGap
    cap_count := E.output.array_count
    cap_obstacles := E.held
    cap_separated := E.heldPair
    capRuns := ∅
    cap_ownership := by simp
    ledger := L0
    keys_side := fun p => ⟨_, rfl⟩
    keys_apart := fun p q => hDisjoint p.val q
    lanes := Z.capLanes
    bank_stock := StandaloneCap.priorStock V Z U.machine_bank_cap_guard U.machine_clear_cap_pad
    bank_stock_apart := hDisjoint
    suffix_stationary := fun lo height hLo hHi => hPark.2 lo height (F.timeline.origin ▸ hLo) hHi
    seedWorld := reflectRegion movie 0 W.wrappedPhysical ∪ Z.world
    seed := F.timeline.origin.symm ▸ hPark.1
    seed_matches := rfl
    outerPrefix := ?_ }
  intro Y hOut hArrival hKeep world hInside
  obtain ⟨input, hPhase, hStage⟩ := Z.retimed_prefix hM Y hOut hArrival hKeep hInside
  refine ⟨input, S.finalOutsideWidth + top, hPhase, ?_, ?_⟩
  · rw [F.timeline.origin, neg_neg, Nat.cast_add, S.finalOutsideWidth_cast]
    ring
  · rw [F.timeline.origin, neg_neg]
    exact hStage

end ContinuousRectangleTilings.ActualDirectionalMoviePlan.Prepared.StandaloneCap
