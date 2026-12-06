import Theorems.RectangleTilingsPreparedForwardOrdinary
import Theorems.RectangleTilingsActualOutsideStock

/-! Join the actual chart outlets and original protected-run outlets at
their common literal face. The joined source family retains its clock,
owner, early stock widths, and late cross-family clearance. -/
set_option autoImplicit false
set_option maxHeartbeats 13500000
set_option maxRecDepth 17000
noncomputable section

namespace ContinuousRectangleTilings.ActualDirectionalMoviePlan.Prepared

open ProjectedArray LiteralCohortTags ScheduledMovieRealization
open scoped Classical

variable {P : Finset (Box 4)} {M : ℕ+} {movie : Fin 4}
  {U : ActualDirectionalMovieStartup P M movie} {R : ActualDirectionalPlanRequests} {K B0 : ℕ}
  {L : ActualDirectionalMoviePlan U R K B0}
  {ι : Type} [DecidableEq ι] {A : HalfOpenLatticeBox 4} {I : Finset ι}
  {B : ι → HalfOpenLatticeBox 4} {kind : ι → DirectionalHoleKind movie} {top : ℕ}
  {S : ScheduledDirectionalMovie P A I B movie M kind U.floor.bottom top L.ScheduledLength
    (L.machine.schedule.gap K) K (L.machine.schedule.maxWidth K B0) (L.machine.schedule.expansion B0) U.early.oldSide U.early.oldCount}
  {W : ScheduledMovieRealization S} {phase : Site 3} {clearance size : ℕ}
  (V : L.Prepared W phase clearance size) (pack : InwardRunPackets (W := W) (L := L))

theorem runReserveApart : Pairwise fun p q =>
    Disjoint (pack.source p).packet.reserve.finsetCells (pack.source q).packet.reserve.finsetCells := by
  intro p q hpq
  simpa only [← pack.packet_eq] using W.run_disjoint hpq

include V in
theorem runSidePositive : 0 < W.minSide := V.runSide.symm ▸ U.early.runSide_pos

abbrev ordinaryRunBatch (c : Finset (PhysicalMovieEvent ι)) :=
  S.protectedRunSourceBatch_withBound S.towardCollector pack.source V.runSidePositive U.machine.rawBound pack.width
    (runReserveApart pack) c

theorem exists_ordinarySourceBatch
    {σ υ : Type} {reverse : Bool} {c : Finset (PhysicalMovieEvent ι)}
    {event : Fin (ActualOutsideMovieScalars.eventSlots K)} {stationary : Finset (Site 3)}
    {boxes : σ → HalfOpenLatticeBox 3} {exitKeys : Finset υ} {exitBoxes : υ → HalfOpenLatticeBox 3}
    (birth : ActualOrdinaryBirth P M movie (projectedLatticeBox A movie) (S.band c) reverse V.grid.room event
      L.ordinary.mesh U.scale L.ordinary.arrayGap U.ordinaryWidth
      (4 * L.D.ordinary.maxPorts * max (2 * L.D.ordinaryBound) 2) L.D.ordinary.arrayBound
      (2 * L.D.ordinary.maxPorts) L.D.ordinary.reserve L.stationGuard L.D.ordinary.guard
      W.wrappedPhysical stationary boxes exitKeys exitBoxes)
    (hDir : S.towardCollector c = !reverse)
    (hClear : ∀ p (r : ↥(W.eventAssignedRuns c)), (birth.sources.footprint p).SeparatedBy
      (W.eventRunBase r.val) (L.stationGuard : ℤ))
    (hOrdRod : stockRodMinimum U U.bankMinimum ≤ U.ordinaryWidth)
    (hRodBuffer : stockRodClearance U U.bankMinimum ≤ L.runBuffer)
    (hGuard : U.cap.separation ≤ L.stationGuard)
    (hShort : L.machine.schedule.maxWidth K B0 + U.floor.bottom + top ≤ clearance)
    (hApart : U.cap.separation + L.machine.schedule.expansion B0 + L.machine.schedule.expansion B0 ≤ clearance) :
    let rawRun := V.ordinaryRunBatch pack c
    let reverseFace : (if S.towardCollector c then (S.band c).upper else (S.band c).lower) =
        if reverse then (S.band c).lower else (S.band c).upper := by rw [hDir]; cases reverse <;> rfl
    let run := rawRun.castFaceDirection reverseFace hDir
    let exterior := birth.sources.weakenBounds U.raw_ordinary (show _ ≤ _ from le_rfl)
    ∃ hDis : Disjoint birth.ports (S.protectedRunSourceRegion S.towardCollector pack.source c),
      let joined := exterior.append run hDis
      joined.count ≤ forwardPorts (L := L) ∧
      StationaryUnaryBatchGeometry (projectedLatticeBox A movie) joined.orientedParkingClip
        (stockRodMinimum U U.bankMinimum) U.machine.rawBound (stockRodClearance U U.bankMinimum)
        U.cap.phasePad U.machine.terminalWidth U.cap.separation L.machine.budget.numerics.sourceGuard := by
  intro rawRun reverseFace run exterior
  have hCapPair : U.cap.separation ≤ U.sourceGuard :=
    ((le_max_right _ _).trans U.cap_guard).trans ((le_max_right _ _).trans U.source_guard)
  have hRodClear : stockRodClearance U U.bankMinimum ≤ U.sourceGuard :=
    max_le U.bank_source_guard (max_le U.cap_clearance U.machine_clearance)
  have hRodM : stockRodMinimum U U.bankMinimum ≤ (M : ℕ) :=
    max_le U.bank_period (max_le U.cap_rod_period U.machine_rod_period)
  have hRunRod : stockRodMinimum U U.bankMinimum ≤ W.minSide := by
    rw [V.runSide]
    exact hRodM.trans (by have h := U.cap_run_wall; omega)
  have hRunTerm : U.machine.terminalWidth ≤ W.minSide := V.runSide.symm ▸ U.terminal_run
  have hRunPad : U.cap.phasePad + (M : ℕ) ≤ W.minSide :=
    V.runSide.symm ▸ (le_max_right _ _).trans U.cap_run_wall
  have hPad : U.cap.phasePad + (M : ℕ) ≤ L.D.ordinary.reserve :=
    L.ordinaryReserve.symm ▸ (le_max_right _ _).trans U.cap_ordinary_wall
  have hBirth : StationaryUnaryBatchGeometry (projectedLatticeBox A movie) birth.sources.orientedParkingClip
      (stockRodMinimum U U.bankMinimum) U.machine.rawBound (stockRodClearance U U.bankMinimum)
      U.cap.phasePad U.machine.terminalWidth U.cap.separation L.machine.budget.numerics.sourceGuard := by
    refine birth.unaryGeometry hRodM hOrdRod U.raw_ordinary ?_ ?_ ?_ hPad U.terminal_ordinary ?_ L.guard_stock
    · rw [L.ordinaryReserve]
      exact hRodClear.trans U.reserve_guard
    · rw [L.ordinaryGuard]
      exact Int.ofNat_le.mpr hRodClear
    · exact (Nat.add_pos_right U.cap.phasePad M.pos).trans_le hPad
    · rw [L.ordinaryGuard]
      exact Int.ofNat_le.mpr hCapPair
  have hPositive (p : ι) (hp : p ∈ I) : (B p).lower movie < (B p).upper movie :=
    sub_pos.mp ((Int.natCast_pos.mpr U.early.minimum_pos).trans_le ((V.geom p hp).minimum_width movie))
  have hRunPair := S.protectedRunBatch_pairwise_oriented_clear S.towardCollector pack.source V.runSidePositive
    U.machine.rawBound pack.width (runReserveApart pack) c hShort (by simpa only [V.expansion] using hApart)
    hPositive V.separated
    (fun r _ _ hn => (pack.pair r hn).lower_gap (Int.ofNat_le.mpr (hCapPair.trans U.run_guard)))
  have hRun : StationaryUnaryBatchGeometry (projectedLatticeBox A movie) rawRun.orientedParkingClip
      (stockRodMinimum U U.bankMinimum) U.machine.rawBound (stockRodClearance U U.bankMinimum)
      U.cap.phasePad U.machine.terminalWidth U.cap.separation L.machine.budget.numerics.sourceGuard :=
    S.protectedRunBatch_unaryBatchGeometry S.towardCollector pack.source V.runSidePositive U.machine.rawBound
      pack.width (runReserveApart pack) c V.geom le_rfl (hRodClear.trans U.physical_guard)
      hRodBuffer L.runBuffer_pos hRunRod hRunTerm hRunPad pack.normal
      (fun r p j hAxis hMovie => ⟨(Int.ofNat_le.mpr (hRodClear.trans U.run_guard)).trans (pack.transverse r p j hAxis hMovie).1,
        (Int.ofNat_le.mpr (hRodClear.trans U.run_guard)).trans (pack.transverse r p j hAxis hMovie).2⟩)
      L.guard_buffer hRunPair
  have hReserve (r : PhysicalRunIndex I kind) : (W.packet r).reserve = (pack.source r).packet.reserve := by rw [pack.packet_eq r]
  obtain ⟨hDis, hJoin, _⟩ := S.protectedRunBatch_append_actualOrdinaryBirth S.towardCollector pack.source V.runSidePositive
    U.machine.rawBound pack.width (runReserveApart pack) c W hReserve birth reverseFace hDir U.raw_ordinary hClear hGuard hBirth hRun
  refine ⟨hDis, ?_, hJoin⟩
  have hOrdCount : birth.sources.count ≤ 4 * K * max (2 * L.D.ordinaryBound) 2 :=
    birth.sources.count_le.trans (by rw [L.ordinaryCount])
  have hRunCount : run.count ≤ K * U.early.runCount :=
    run.count_le.trans (by rw [V.runCount]; exact Nat.mul_le_mul_right U.early.runCount V.card_le)
  exact (Nat.add_le_add hOrdCount hRunCount).trans (by
    simp only [forwardPorts, ActualOutsideMovieScalars.portsPerCell, ActualDirectionalCountedSources.sizing]
    omega)

end ContinuousRectangleTilings.ActualDirectionalMoviePlan.Prepared
