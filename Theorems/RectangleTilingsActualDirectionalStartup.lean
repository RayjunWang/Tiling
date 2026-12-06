import Theorems.RectangleTilingsActualMovieMachineCompletion
import Theorems.RectangleTilingsActualRawCapLookahead
import Theorems.RectangleTilingsOrdinarySourcePlanner
import Theorems.RectangleTilingsActualBottomBootstrap
import Theorems.RectangleTilingsCapWideEarlyCutoff

/-! Choose the common early physical minimum before the outside inventory.
The actual machine, cap and ordinary event compilers retain their exact
count-first contracts after the protected scheduler chooses its widths. -/

set_option autoImplicit false
set_option maxHeartbeats 45000000
set_option maxRecDepth 18000
noncomputable section

namespace ContinuousRectangleTilings

open ProjectedArray LiteralCohortTags
open scoped Classical

def CountedOutsideOrdinaryCompiler (P : Finset (Box 4)) (M : ℕ+) (movie : Fin 4)
    (phase : OrdinarySourcePhase M) (width reserve scale minimum : ℕ) (guard : ℤ) : Prop :=
  ∀ K : ℕ, ∃ (E : OrdinaryScalarInputs M) (bound : ℕ),
    E.physicalMinimum = minimum ∧ E.period = phase.period ∧ E.scale = scale ∧ E.reserve = reserve ∧ E.maxPorts = K ∧
    E.minimum = phase.minimum ∧ E.aperture = phase.aperture ∧ E.sourceRadius = phase.sourceRadius ∧
    E.collarCutoff = phase.collarCutoff ∧ E.need = phase.need ∧ E.guard = guard ∧
    ∀ stationaryBound : ℕ, ∃ qFat qClear : ℕ, 0 < qFat ∧ 0 < qClear ∧
    ∀ requestedArrayGap stationaryMinimum stationaryGuard : ℕ,
    ∃ L : OrdinaryLateScalars E qFat qClear requestedArrayGap stationaryMinimum stationaryGuard,
      ShoulderedScheduledEventAtScalars P movie M width E.minimum phase.lower phase.upper E.aperture E.guard
        E.sourceRadius E.collarCutoff E.need E.period E.reserve E.scale E.nativeK E.nativeFat E.periodicFat E.receiverK
        E.receiverAperture E.pad E.fineT E.maxPorts stationaryBound E.arrayBound E.regularFat E.regularClear
        L.packetGap L.receiverDepth L.chartFat E.nativeGap E.nativeDepth bound

def CountedOutsideCapCompiler (P : Finset (Box 4)) (M : ℕ+) (movie : Fin 4)
    (E : ActualCapStartupScalars M) (scale : ℕ) : Prop :=
  ∀ capCount : ℕ, ∃ coarse arrayBound portBound : ℕ, 0 < coarse ∧
    ∀ physicalBound nativeCount sourceCount : ℕ,
    ∃ nativeGuard sourceGap positiveRoom : ℕ, 0 < nativeGuard ∧ 0 < sourceGap ∧ 0 < positiveRoom ∧
    ∀ requestedGap requestedSpace : ℕ,
    ∃ L : ActualCapLateScalars M,
      L.nativeGuard = nativeGuard ∧ L.sourceGap = sourceGap ∧ L.positiveRoom = positiveRoom ∧
      0 < L.nativeGuard ∧ 0 < L.sourceGap ∧ 0 < L.positiveRoom ∧
      requestedGap ≤ L.arrayGap ∧ L.nativeGuard ≤ L.arrayGap ∧
      requestedSpace ≤ L.space ∧ L.sourceGap ≤ L.space ∧
      L.space ≤ L.eventPadding ∧ (M : ℕ) ∣ L.eventPadding ∧
      ActualCapEmitterCompiler P M movie E.aperture E.capPad (E.capGuard : ℤ) E.emitterTop E.radius
        scale capCount coarse arrayBound portBound L.arrayGap (L.space : ℤ) L.roomFloor ∧
      ActualCapPositiveParkingCompiler P M movie E.minimumPort E.minimumPhysical E.rodMinimum E.rawBound
        E.minWidth E.phasePad E.clearance E.separation E.slotNeed physicalBound nativeCount sourceCount
        L.nativeGuard L.sourceGap L.positiveRoom ∧
      ActualCapPositiveParkingCompilerWithFixed P M movie E.minimumPort E.minimumPhysical E.rodMinimum E.rawBound
        E.minWidth E.phasePad E.clearance E.separation E.slotNeed physicalBound nativeCount sourceCount
        L.nativeGuard L.sourceGap L.positiveRoom ∧
      ∀ far : ℕ, E.capPad ≤ far → ∃ roomFloor : ℕ,
        ActualCapEmitterFarCompiler P M movie E.aperture E.capPad (E.capGuard : ℤ) E.emitterTop E.radius
          scale capCount coarse arrayBound portBound L.arrayGap (L.space : ℤ) far roomFloor

def ActualBottomBootstrapAt (P : Finset (Box 4)) (M : ℕ+) (movie : Fin 4)
    (bottom minimum : ℕ) : Prop :=
  ∀ countBound B0 reserveWidth : ℕ,
    ∃ G L : ℕ, minimum ≤ G ∧ 0 < L ∧
    ∀ {ι : Type} [DecidableEq ι] {A : HalfOpenLatticeBox 4} {I : Finset ι} {B : ι → HalfOpenLatticeBox 4}
      {kind : ι → DirectionalHoleKind movie} {top length gap maxWidth oldExpansion a K : ℕ}
      {S : ScheduledDirectionalMovie P A I B movie M kind bottom top length gap countBound maxWidth oldExpansion a K}
      (W : ScheduledMovieRealization S) (scale : ℕ),
    W.expansion = reserveWidth → I.card ≤ countBound →
    (∀ j, (L : ℤ) ≤ A.upper j - A.lower j) →
    (∀ p ∈ I, DirectionalHoleAdmissible A (B p) movie M minimum B0 G (kind p)) →
    ((I : Set ι).Pairwise fun p q => (B p).SeparatedBy (B q) (G : ℤ)) →
    finiteRegionCharge P (A.finsetCells \ W.rawPhysical) = 0 →
    PositiveArrayStage (projectedLatticeBox A movie).finsetCells
      (ArrayBoundary.empty P movie scale) (ArrayBoundary.empty P movie scale)
      (W.wrappedPhysical ∩ extrudedRegion movie (A.lower movie) (bottom + S.initialOutsideWidth)
        (projectedLatticeBox A movie).finsetCells)
      (A.lower movie) (bottom + S.initialOutsideWidth)

structure ActualDirectionalEarlyPrerequisites where
  registryMinimum : ℕ
  bankMinimum : ℕ
  bridgeMinimum : ℕ
  scaleMinimum : ℕ

structure ActualDirectionalMovieStartup (P : Finset (Box 4)) (M : ℕ+) (movie : Fin 4) where
  machine : ActualMachineEarlyScalars
  cap : ActualCapStartupScalars M
  palette_twoAxis : TwoAxisCondition P
  palette_period : ∀ Q ∈ P, ∀ j, (Q j : ℕ) ∣ (M : ℕ)
  primitive_cap_outlet : PrimitiveCapOutletEmitter P M cap.aperture
  phase : OrdinarySourcePhase M
  ordinaryWidth : ℕ
  ordinaryReserve : ℕ
  ordinaryMinimum : ℕ
  registryMinimum : ℕ
  registry_physical : registryMinimum ≤ ordinaryMinimum
  bankMinimum : ℕ
  bridgeMinimum : ℕ
  sourceGuard : ℕ
  ordinaryFine : ℕ
  ordinaryPad : ℕ
  ordinaryOpening : ℕ
  scale : ℕ
  cutoff : ℕ
  capMinimum : ℕ
  workingScale : ℕ
  spineMinimum : ℕ
  kAxis : Fin 3 → ℕ
  oldFat : Fin 3 → ℕ
  oldClear : Fin 3 → ℕ
  runSideBound : ℕ
  runPairGap : ℕ
  runGroupBound : ℕ
  bottomMinimum : ℕ
  floor : MovieEarlyFloors
  early : MovieEarlySizes M floor
  bottom_pos : 0 < floor.bottom
  bottom_period : (M : ℕ) ∣ floor.bottom
  bottom_minimum : bottomMinimum ≤ early.minimum
  min_machine : machine.minimumPhysical ≤ early.minimum
  min_exterior : machine.exteriorMinimum ≤ early.minimum
  min_spine : spineMinimum ≤ early.minimum
  min_cap : cap.minimumPhysical ≤ early.minimum
  min_ordinary : ordinaryMinimum ≤ early.minimum
  scale_pos : 0 < scale
  scale_period : Nat.ModEq (M : ℕ) scale 1
  scale_machine : machine.minimumPhysical ≤ scale
  scale_spine : spineMinimum ≤ scale
  scale_cap : cap.minimumPhysical ≤ scale
  cutoff_pos : 0 < cutoff
  cutoff_period : cutoff ≤ (M : ℕ)
  exterior_period : machine.exteriorMinimum ≤ (M : ℕ)
  bank_period : bankMinimum ≤ (M : ℕ)
  bank_terminal : bankMinimum ≤ machine.terminalWidth
  bank_pad : bankMinimum ≤ machine.phasePad
  bank_source_guard : bankMinimum ≤ sourceGuard
  bridge_terminal : bridgeMinimum ≤ machine.terminalWidth
  exterior_terminal : machine.exteriorMinimum ≤ machine.terminalWidth
  exterior_pad : machine.exteriorMinimum ≤ machine.phasePad
  raw_face : machine.aperture + (M : ℕ) ≤ machine.rawBound
  raw_terminal : machine.terminalWidth + (M : ℕ) ≤ machine.rawBound
  raw_cap : cap.aperture + (M : ℕ) ≤ machine.rawBound
  raw_ordinary : ordinaryWidth + (M : ℕ) ≤ machine.rawBound
  raw_run : runSideBound ≤ machine.rawBound
  cap_raw_ordinary : ordinaryWidth + (M : ℕ) ≤ cap.rawBound
  cap_aperture_pos : 0 < cap.aperture
  wide_cap_cutoff_top :
    capWideEarlyCutoff palette_twoAxis M palette_period cap_aperture_pos primitive_cap_outlet ≤ floor.top
  wide_cap_cutoff_scale :
    capWideEarlyCutoff palette_twoAxis M palette_period cap_aperture_pos primitive_cap_outlet ≤ scale
  wide_cap_cutoff_physical :
    capWideEarlyCutoff palette_twoAxis M palette_period cap_aperture_pos primitive_cap_outlet ≤ early.minimum
  wide_cap_scale : 2 * max cap.capGuard cap.aperture + 2 * cap.aperture + 2 * (M : ℕ) ≤ scale
  wide_cap_physical : 2 * max cap.capGuard cap.aperture + 2 * cap.aperture + 2 * (M : ℕ) ≤ early.minimum
  wide_cap_pad_scale : cap.capPad ≤ scale
  wide_cap_pad_physical : cap.capPad ≤ early.minimum
  cap_raw_aperture : cap.aperture + (M : ℕ) ≤ cap.rawBound
  raw_agree : machine.rawBound = cap.rawBound
  cap_raw_machine : cap.rawBound ≤ machine.rawBound
  cap_rod_pos : 0 < cap.rodMinimum
  cap_rod_aperture : cap.rodMinimum ≤ cap.aperture
  cap_rod_period : cap.rodMinimum ≤ (M : ℕ)
  machine_rod_pos : 0 < machine.rodMinimum
  machine_rod_period : machine.rodMinimum ≤ (M : ℕ)
  machine_rod_cap : machine.rodMinimum ≤ cap.aperture
  cutoff_capPad : cutoff ≤ cap.capPad
  cap_slot_period_floor : (M : ℕ) ≤ cap.slotNeed
  cap_raw_run : runSideBound ≤ cap.rawBound
  cap_short : max cap.minimumPort cap.transverse ≤ cap.aperture
  cap_guard : max cap.clearance cap.separation ≤ cap.capGuard
  bridge_cap_guard : bridgeMinimum ≤ cap.capGuard
  machine_bank_cap_guard : max bankMinimum machine.clearance ≤ cap.capGuard
  machine_clear_cap_pad : machine.clearance ≤ cap.capPad
  cap_clear_normal : max cutoff (cap.phasePad + (M : ℕ)) ≤ cap.clearance
  cap_recoding_pad : max cap.aperture (max cap.clearance (cap.phasePad + (M : ℕ))) ≤ cap.capPad
  cap_slot_pos : 0 < cap.slot
  cap_slot_period : (M : ℕ) ∣ cap.slot
  cap_needs : cap.slotNeed ≤ cap.slot
  terminal_cutoff : cutoff ≤ machine.terminalWidth
  terminal_spine : spineMinimum ≤ machine.terminalWidth
  terminal_aperture : machine.terminalWidth ≤ machine.aperture
  terminal_cap : cap.minWidth = machine.terminalWidth
  terminal_cap_aperture : machine.terminalWidth ≤ cap.aperture
  terminal_ordinary : machine.terminalWidth ≤ ordinaryWidth
  ordinary_period_width : (M : ℕ) ≤ ordinaryWidth
  terminal_run : machine.terminalWidth ≤ early.runSide
  cap_pad : machine.phasePad ≤ cap.phasePad
  ordinary_wall : max cutoff (machine.phasePad + (M : ℕ)) ≤ ordinaryReserve
  run_wall : max cutoff (machine.phasePad + (M : ℕ)) ≤ early.runSide
  run_pad : runSideBound ≤ early.padding
  raw_event_pad : machine.rawBound ≤ early.padding
  ordinary_time : phase.ordinaryTime ≤ early.padding
  ordinary_lower : max phase.lower phase.minimum ≤ early.padding
  ordinary_upper : phase.upper ≤ early.padding
  cap_top : cap.topFloor ≤ floor.top
  cap_outlet_time : 2 * cap.aperture + (M : ℕ) ≤ floor.top
  cap_top_pos : 0 < cap.topFloor
  top_successor_le : floor.top + (M : ℕ) + 1 ≤ early.minimum
  lookCutoff : ℕ
  look_top : lookCutoff ≤ floor.top
  machine_slot : machine.slot ≤ early.slot
  cap_slot : cap.slot ≤ early.slot
  source_guard : max machine.originalGuard cap.capGuard ≤ sourceGuard
  machine_clearance : machine.clearance ≤ sourceGuard
  cap_clearance : cap.clearance ≤ sourceGuard
  physical_guard : sourceGuard ≤ early.minimum
  reserve_guard : sourceGuard ≤ ordinaryReserve
  cap_transverse : cap.transverse ≤ machine.terminalWidth
  cap_terminal_port : cap.minimumPort ≤ machine.terminalWidth
  cap_ordinary_wall : max cutoff (cap.phasePad + (M : ℕ)) ≤ ordinaryReserve
  cap_run_wall : max cutoff (cap.phasePad + (M : ℕ)) ≤ early.runSide
  run_guard : sourceGuard ≤ runPairGap
  aperture_transverse : machine.transverse ≤ machine.aperture
  aperture_rods : max machine.rodMinimum machine.minimumPort ≤ machine.aperture
  machine_guard : machine.separation ≤ machine.originalGuard
  stage_pos : 0 < machine.stageHeight
  stage_period : (M : ℕ) ∣ machine.stageHeight
  machine_needs : ∀ j, machine.collarNeeds j ≤ machine.slotNeed
  machine_owned : ∀ N, ∃ trackCount exportBound : ℕ, ∀ trackSpace, ∃ arrayGap roomFloor : ℕ,
    OwnedMachineCompilerAt P M movie machine.aperture machine.stageHeight scale N trackCount exportBound
      trackSpace arrayGap roomFloor (machine.originalGuard : ℤ)
  machine_faces : ∀ exportBound obstacleCount sourceBound obstacleBound gap margin,
    ∃ roomWidth : ℕ, 0 < roomWidth ∧
    MachineCollectorFaceCompilerAt P M movie machine.terminalWidth machine.slotNeed machine.transverse
      machine.slot machine.aperture exportBound obstacleCount sourceBound obstacleBound gap margin roomWidth
  machine_collars : ∀ physicalBound nativeCount sourceCount trackCount,
    ∃ L : ActualMachineCollarScalars, 0 < L.guard ∧ 0 < L.width ∧ 0 < L.height ∧
      L.sourceGap = max (L.guard + (machine.rodMinimum + 2 * (machine.fine : ℕ) : ℕ)) (machine.separation : ℤ) ∧
      RegisteredMachineCollarCompilerAt P M movie machine.minimumPort machine.minimumPhysical machine.rodMinimum
        machine.rawBound machine.terminalWidth machine.phasePad machine.clearance machine.separation machine.collarNeeds
        machine.fine scale physicalBound nativeCount sourceCount trackCount L.roomGap L.roomFloor L.guard L.width L.height L.sourceGap
  machine_exterior : ∀ laneCount oldCount oldBound,
    ∃ fat clearance : ℕ, 0 < fat ∧ 0 < clearance ∧
    BankedMachineExteriorCompilerAt P M movie machine.exteriorMinimum laneCount oldCount oldBound fat clearance
  machine_center : ∀ physicalBound rawBound physicalCount sourceCount,
    ∃ B : ParkedCollectorCenterBudget P M movie cutoff machine.terminalWidth capMinimum workingScale machine.rawBound
      machine.phasePad physicalBound rawBound physicalCount sourceCount kAxis oldFat oldClear,
      B.spineMinimum ≤ spineMinimum
  cap_counted : CountedOutsideCapCompiler P M movie cap scale
  cap_timed : ActualCapTimedBankCompiler P M movie cap.minWidth cap.slot cap.transverse
  cap_native : ActualCapNativeColumnCompiler P M movie cap.capPad cap.radius cap.nativeTop
  cap_lookahead : ActualCapLookaheadCompiler P M cap.lookaheadTop
  cap_raw_lookahead : ActualCapRawLookaheadCompiler P M movie lookCutoff
  cap_attached : ActualCapAttachedChartCompiler P M cap.attachedTop
  cap_standalone : ActualCapStandaloneChartCompiler P M cap.standaloneTop
  ordinary_counted : CountedOutsideOrdinaryCompiler P M movie phase ordinaryWidth ordinaryReserve scale ordinaryMinimum sourceGuard
  bottom_bootstrap : ActualBottomBootstrapAt P M movie floor.bottom bottomMinimum
  compile : ∀ K B0 guard buffer : ℕ, 0 < buffer → ∃ baseMinimum : ℕ,
    (∃ B : RealizedMovieSizing early, baseMinimum ≤ B.basePadding ∧
      B.FillsScheduledMovie P movie K B0 runSideBound runPairGap runGroupBound guard buffer) →
    ∃ G L : ℕ, early.minimum ≤ G ∧ 0 < L ∧ DirectionalFillerAt P M movie early.minimum K B0 G L


theorem TwoAxisCondition.exists_actualDirectionalMovieStartup_withPrerequisites_four
    {P : Finset (Box 4)} (hP : TwoAxisCondition P) (movie : Fin 4) :
    ∃ D : ℕ, 0 < D ∧
    ∀ (M : ℕ+) (hM : ∀ Q ∈ P, ∀ j, (Q j : ℕ) ∣ (M : ℕ)), D ≤ (M : ℕ) →
    ∀ need : ActualDirectionalEarlyPrerequisites, need.bankMinimum ≤ (M : ℕ) →
    ∃ U : ActualDirectionalMovieStartup P M movie,
      U.registryMinimum = need.registryMinimum ∧ U.bankMinimum = need.bankMinimum ∧
      U.bridgeMinimum = need.bridgeMinimum ∧ need.scaleMinimum ≤ U.scale := by
  obtain ⟨dM, hdM, startMachine⟩ := hP.exists_actualMachineEarlyScalars_orderedApertureFirst_four movie
  obtain ⟨dC, hdC, startCap⟩ := hP.exists_actualCapStartupScalars_unaryFirst_withPadFloor_four movie
  obtain ⟨dO, hdO, startOrdinary⟩ := exists_ordinarySourcePlanner_preselectedMinimum_four hP movie
  obtain ⟨dP, cutoff, hdP, hCut, hCutPeriod, startCenter⟩ := hP.exists_uniformParkedCollectorCenterBudget_four movie
  obtain ⟨dS, hdS, startScheduler⟩ := hP.exists_uniformDirectionalFiller_from_realizedMovie movie
  obtain ⟨dB, hdB, startBottom⟩ := hP.exists_uniform_realizedBottomBootstrap_four movie
  let D := dM + dC + dO + dP + dS + dB
  refine ⟨D, by dsimp [D]; omega, ?_⟩
  intro M hM hD need hBankPeriod
  dsimp only [D] at hD
  obtain ⟨lookCutoff, lookahead⟩ := hP.exists_actualCapRawLookaheadCompiler M hM movie
  obtain ⟨machinePhysical, extMinimum, _, _, hExteriorPeriod, startMachine⟩ := startMachine M hM (by omega)
  obtain ⟨capTransverse, capPort, capPhysical, _, _, _, _, hCapRodPos, _, startCap⟩ := startCap M hM (by omega)
  obtain ⟨spineMinimum, _, startCenter⟩ := startCenter M hM (by omega)
  let workingNeed := max machinePhysical spineMinimum
  let a := 1 + workingNeed * (M : ℕ)
  have ha : workingNeed ≤ a := by
    have hn := Nat.le_mul_of_pos_right workingNeed M.pos
    dsimp only [a]
    omega
  have haPhase : Nat.ModEq (M : ℕ) a 1 := by
    unfold Nat.ModEq a
    simp [Nat.add_mod]
  obtain ⟨capMin, _, startCenter⟩ := startCenter a ((le_max_right _ _).trans ha) haPhase
  let terminalCore := max cutoff (max spineMinimum (max (max capPort capTransverse) extMinimum))
  let terminalFloor := max terminalCore (max need.bankMinimum need.bridgeMinimum)
  let padFloor := max (max capMin cutoff) (max extMinimum need.bankMinimum)
  obtain ⟨aperture, terminal, pad, _, _, hTerminal, hPad, hTerminalAperture, machine⟩ :=
    startMachine a ((le_max_left _ _).trans ha) haPhase terminalFloor terminalFloor padFloor le_rfl
  have hTerminalCore : terminalCore ≤ terminal := (le_max_left _ _).trans hTerminal
  have hCutTerminal : cutoff ≤ terminal := (le_max_left _ _).trans hTerminalCore
  have hSpineTerminal : spineMinimum ≤ terminal := (le_max_left _ _).trans ((le_max_right _ _).trans hTerminalCore)
  have hCapTerminal' : max capPort capTransverse ≤ terminal :=
    (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hTerminalCore))
  have hCapTerminal : capPort ≤ terminal := (le_max_left _ _).trans hCapTerminal'
  have hCapTransverse : capTransverse ≤ terminal := (le_max_right _ _).trans hCapTerminal'
  have hExteriorTerminal : extMinimum ≤ terminal :=
    (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hTerminalCore))
  have hCapPad : capMin ≤ pad := (le_max_left _ _).trans ((le_max_left _ _).trans hPad)
  have hCutPad : cutoff ≤ pad := (le_max_right _ _).trans ((le_max_left _ _).trans hPad)
  have hExteriorPad : extMinimum ≤ pad := (le_max_left _ _).trans ((le_max_right _ _).trans hPad)
  obtain ⟨outletMinimum, _, primitiveOutlet⟩ := hP.exists_primitiveCapOutletEmitter_four_allWidths M hM
  obtain ⟨capAperture, capPad, _, hCapApertureFloor, hCapPad', cap⟩ := startCap (max aperture outletMinimum) pad
  have hCapAperture : aperture ≤ capAperture := (le_max_left _ _).trans hCapApertureFloor
  have hCapOutlet : outletMinimum ≤ capAperture := (le_max_right _ _).trans hCapApertureFloor
  obtain ⟨ordinaryWidth, _, hOrdinaryWidth, ordinary⟩ := startOrdinary M hM (by omega) (max terminal (M : ℕ))
  let wallFloor := max cutoff (max pad capPad + (M : ℕ))
  let runFloor := max terminal wallFloor
  obtain ⟨runSide, runHalfCount, runBound, hRunSide, _, scheduler⟩ :=
    startScheduler M hM (by omega) runFloor
  let raw := max (aperture + (M : ℕ)) (max (capAperture + (M : ℕ)) (max (ordinaryWidth + (M : ℕ)) runBound))
  obtain ⟨machine, hApEq, hTermEq, hPadEq, hMachineRawEq, hMachinePhys, hExteriorEq, _, hH, _, hMachineRodPos, hMachineRodPeriod,
    _, hTransverse, hRod, hRaw, hRawAp, hRawTerminal, _, _, _, hGuard, hHPeriod, _, _, _, _, _, hNeeds,
    hOwned, hFaces, hCollars, hExterior⟩ := machine raw 0
  let capGuardFloor := max (max need.bankMinimum machine.clearance) need.bridgeMinimum
  obtain ⟨cap, hCapTransverseEq, hCapPortEq, hCapPhysical, hCapRodEq, hCapApEq, hCapPadEq, hCapTerminalEq, hCapRawEq,
    hCapAperturePos, _, _, _, hCapTopPos, hCapTrans, hCapPort, hCapRodAperture, hCapRodPeriod, _, hCapRaw,
    hCapApertureRaw, _, _, _, hCapRecodingPad, hCapEmitPad, hCapPadClear, hCapGuard, hCapSlot, hCapSlotPeriod, hCapNeed, hCapSlotMin,
    hCapTimed, hCapNative, hCapLook, hCapAttached, hCapStandalone, capCounted⟩ := cap raw terminal capGuardFloor (max need.bankMinimum machine.clearance)
  let srcGuard := max need.bankMinimum (max machine.originalGuard (max machine.clearance cap.capGuard))
  obtain ⟨phase, ordinary⟩ := ordinary (srcGuard : ℤ) (Int.natCast_nonneg _)
  let reserveFloor := max wallFloor srcGuard
  let reserve := (phase.period : ℕ) * (reserveFloor + 1)
  have hReserve : 0 < reserve := Nat.mul_pos phase.period.pos (Nat.succ_pos _)
  have hReservePer : (phase.period : ℤ) ∣ (reserve : ℤ) := by
    exact_mod_cast (dvd_mul_right (phase.period : ℕ) (reserveFloor + 1))
  have hReserveFloor : reserveFloor ≤ reserve :=
    (Nat.le_succ _).trans (Nat.le_mul_of_pos_left _ phase.period.pos)
  have hWall : wallFloor ≤ reserve := (le_max_left _ _).trans hReserveFloor
  have hMachineWall : max cutoff (pad + (M : ℕ)) ≤ wallFloor :=
    max_le_max le_rfl (Nat.add_le_add_right (le_max_left _ _) _)
  have hCapWall : max cutoff (capPad + (M : ℕ)) ≤ wallFloor :=
    max_le_max le_rfl (Nat.add_le_add_right (le_max_right _ _) _)
  have hCapEmit : PrimitiveCapOutletEmitter P M cap.aperture :=
    hCapApEq.symm ▸ primitiveOutlet capAperture hCapOutlet
  let wideCutoff := capWideEarlyCutoff hP M hM hCapAperturePos hCapEmit
  let wideThin := 2 * max cap.capGuard cap.aperture + 2 * cap.aperture + 2 * (M : ℕ)
  let wideEarly := max wideCutoff (max wideThin cap.capPad)
  let scaleCore := max machine.scaleMinimum (max cap.scaleMinimum (max workingNeed capPhysical))
  let scaleFloor := max (max need.scaleMinimum wideEarly) scaleCore
  obtain ⟨scale, hScale, hScaleFloor, _, hScalePhase, ordinary⟩ :=
    ordinary reserve hReservePer hReserve scaleFloor
  have hScaleCore : scaleCore ≤ scale := (le_max_right _ _).trans hScaleFloor
  have hScaleWide : wideEarly ≤ scale := (le_max_right _ _).trans ((le_max_left _ _).trans hScaleFloor)
  have hMachineScale : machine.scaleMinimum ≤ scale := (le_max_left _ _).trans hScaleCore
  have hCapScale : cap.scaleMinimum ≤ scale := (le_max_left _ _).trans ((le_max_right _ _).trans hScaleCore)
  have hPhysicalScale : workingNeed ≤ scale :=
    (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hScaleCore))
  obtain ⟨ordinaryMinimum, _, ordinaryFine, ordinaryPad, ordinaryOpening, hRegistryPhysical, ordinary⟩ :=
    ordinary wallFloor 0 0 0 need.registryMinimum
  let bottom := (M : ℕ)
  have hBottom : 0 < bottom := M.pos
  have hBottomPer : (M : ℕ) ∣ bottom := dvd_refl _
  obtain ⟨bottomMin, _, _, bootstrap⟩ := startBottom M hM (by omega) bottom hBottom hBottomPer
  obtain ⟨runGroupBound, scheduler⟩ := scheduler srcGuard
  let capTop := max cap.topFloor (max (max lookCutoff wideCutoff) (2 * cap.aperture + (M : ℕ)))
  let floor : MovieEarlyFloors :=
    ⟨max machine.rawBound (max runBound (max phase.ordinaryTime (max (max phase.lower phase.minimum) phase.upper))),
      bottom, capTop, bottomMin + machinePhysical + extMinimum + spineMinimum + capPhysical + ordinaryMinimum + srcGuard + wideEarly + (capTop + (M : ℕ) + 1),
      max machine.slot cap.slot⟩
  obtain ⟨early, hRun, _, schedule⟩ := scheduler floor
  have hSourceCounted : CountedOutsideOrdinaryCompiler P M movie phase ordinaryWidth reserve scale ordinaryMinimum srcGuard := by
    intro K
    obtain ⟨E, bound, hMin, _, _, _, _, hPeriod, hCommonScale, hReserve, hK, hMinimum, hAp,
      hRad, hCut, hNeed, hSrc, _, _, _, _, _, _, _, compile⟩ := ordinary K
    exact ⟨E, bound, hMin, hPeriod, hCommonScale, hReserve, hK, hMinimum, hAp, hRad, hCut, hNeed, hSrc, compile⟩
  have hFloor (n : ℕ) (hn : n ≤ floor.physical) : n ≤ early.minimum := hn.trans early.physical_le
  have hWidePhysical : wideEarly ≤ early.minimum :=
    hFloor wideEarly ((Nat.le_add_left _ _).trans (Nat.le_add_right _ _))
  have hMachinePhysical' : machine.minimumPhysical ≤ scale := by
    rw [hMachinePhys]
    exact (le_max_left _ _).trans hPhysicalScale
  obtain ⟨kAxis, oldFat, oldClear, _, centerCounted⟩ :=
    startCenter machine.rawBound machine.phasePad (hPadEq ▸ hCapPad)
  refine ⟨{
    machine := machine
    cap := cap
    palette_twoAxis := hP
    palette_period := hM
    primitive_cap_outlet := hCapEmit
    phase := phase
    ordinaryWidth := ordinaryWidth
    ordinaryReserve := reserve
    ordinaryMinimum := ordinaryMinimum
    registryMinimum := need.registryMinimum
    registry_physical := hRegistryPhysical
    bankMinimum := need.bankMinimum
    bridgeMinimum := need.bridgeMinimum
    sourceGuard := srcGuard
    ordinaryFine := ordinaryFine
    ordinaryPad := ordinaryPad
    ordinaryOpening := ordinaryOpening
    scale := scale
    cutoff := cutoff
    capMinimum := capMin
    workingScale := a
    spineMinimum := spineMinimum
    kAxis := kAxis
    oldFat := oldFat
    oldClear := oldClear
    runSideBound := runBound
    runPairGap := srcGuard
    runGroupBound := runGroupBound
    bottomMinimum := bottomMin
    floor := floor
    early := early
    bottom_pos := hBottom
    bottom_period := hBottomPer
    bottom_minimum := hFloor _ (by dsimp [floor]; omega)
    min_machine := hFloor _ (by rw [hMachinePhys]; dsimp [floor]; omega)
    min_exterior := hFloor _ (by rw [hExteriorEq]; dsimp [floor]; omega)
    min_spine := hFloor _ (by dsimp [floor]; omega)
    min_cap := hFloor _ (by rw [hCapPhysical]; dsimp [floor]; omega)
    min_ordinary := hFloor _ (by dsimp [floor]; omega)
    scale_pos := hScale
    scale_period := hScalePhase
    scale_machine := hMachinePhysical'
    scale_spine := (le_max_right _ _).trans hPhysicalScale
    scale_cap := by rw [hCapPhysical]; exact (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hScaleCore))
    cutoff_pos := hCut
    cutoff_period := hCutPeriod.trans (show dP ≤ (M : ℕ) by omega)
    exterior_period := by rwa [hExteriorEq]
    bank_period := hBankPeriod
    bank_terminal := by rw [hTermEq]; exact (le_max_left _ _).trans ((le_max_right _ _).trans hTerminal)
    bank_pad := by rw [hPadEq]; exact (le_max_right _ _).trans ((le_max_right _ _).trans hPad)
    bank_source_guard := le_max_left _ _
    bridge_terminal := by rw [hTermEq]; exact (le_max_right _ _).trans ((le_max_right _ _).trans hTerminal)
    exterior_terminal := by rwa [hExteriorEq, hTermEq]
    exterior_pad := by rwa [hExteriorEq, hPadEq]
    raw_face := hRawAp
    raw_terminal := hRawTerminal
    raw_cap := by rw [hCapApEq]; exact (le_max_left _ _).trans ((le_max_right _ _).trans hRaw)
    raw_ordinary := (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hRaw))
    raw_run := (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hRaw))
    cap_raw_ordinary := (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hCapRaw))
    cap_aperture_pos := hCapAperturePos
    wide_cap_cutoff_top := (le_max_right _ _).trans ((le_max_left _ _).trans (le_max_right _ _))
    wide_cap_cutoff_scale := (le_max_left _ _).trans hScaleWide
    wide_cap_cutoff_physical := (le_max_left _ _).trans hWidePhysical
    wide_cap_scale := (le_max_left _ _).trans ((le_max_right _ _).trans hScaleWide)
    wide_cap_physical := (le_max_left _ _).trans ((le_max_right _ _).trans hWidePhysical)
    wide_cap_pad_scale := (le_max_right _ _).trans ((le_max_right _ _).trans hScaleWide)
    wide_cap_pad_physical := (le_max_right _ _).trans ((le_max_right _ _).trans hWidePhysical)
    cap_raw_aperture := hCapApertureRaw
    raw_agree := by
      have hA : aperture + (M : ℕ) ≤ raw := le_max_left _ _
      have hC : capAperture + (M : ℕ) ≤ raw := (le_max_left _ _).trans (le_max_right _ _)
      rw [hMachineRawEq, hCapRawEq, max_eq_left (max_le hA ((Nat.add_le_add_right hTerminalAperture _).trans hA)),
        max_eq_left hC]
    cap_raw_machine := by rw [hCapRawEq]; exact max_le hRaw ((le_max_left _ _).trans ((le_max_right _ _).trans hRaw))
    cap_rod_pos := hCapRodEq ▸ hCapRodPos
    cap_rod_aperture := hCapRodAperture
    cap_rod_period := hCapRodPeriod
    machine_rod_pos := hMachineRodPos
    machine_rod_period := hMachineRodPeriod
    machine_rod_cap := ((le_max_left _ _).trans hRod).trans (by rwa [hApEq, hCapApEq])
    cutoff_capPad := (hCutTerminal.trans (hTerminalAperture.trans (hCapApEq ▸ hCapAperture))).trans
      ((le_max_left _ _).trans hCapRecodingPad)
    cap_slot_period_floor := hCapSlotMin
    cap_raw_run := (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hCapRaw))
    cap_short := max_le hCapPort hCapTrans
    cap_guard := (le_max_right _ _).trans hCapGuard
    bridge_cap_guard := (le_max_right _ _).trans ((le_max_left _ _).trans hCapGuard)
    machine_bank_cap_guard := (le_max_left _ _).trans ((le_max_left _ _).trans hCapGuard)
    machine_clear_cap_pad := (le_max_right _ _).trans hCapEmitPad
    cap_clear_normal := max_le
      ((hCutPad.trans (by rwa [hCapPadEq])).trans ((Nat.le_add_right _ _).trans hCapPadClear)) hCapPadClear
    cap_recoding_pad := hCapRecodingPad
    cap_slot_pos := hCapSlot
    cap_slot_period := hCapSlotPeriod
    cap_needs := hCapNeed
    terminal_cutoff := by rwa [hTermEq]
    terminal_spine := by rwa [hTermEq]
    terminal_aperture := by rwa [hTermEq, hApEq]
    terminal_cap := by rw [hCapTerminalEq, hTermEq, max_eq_right hCapTerminal]
    terminal_cap_aperture := by rw [hTermEq, hCapApEq]; exact hTerminalAperture.trans hCapAperture
    terminal_ordinary := by rw [hTermEq]; exact (le_max_left _ _).trans hOrdinaryWidth
    ordinary_period_width := (le_max_right _ _).trans hOrdinaryWidth
    terminal_run := by rw [hTermEq, hRun]; exact (le_max_left _ _).trans hRunSide
    cap_pad := by rwa [hPadEq, hCapPadEq]
    ordinary_wall := by rw [hPadEq]; exact hMachineWall.trans hWall
    run_wall := by rw [hPadEq, hRun]; exact hMachineWall.trans ((le_max_right _ _).trans hRunSide)
    run_pad := (le_max_left _ _).trans ((le_max_right _ _).trans early.event_le)
    raw_event_pad := (le_max_left _ _).trans early.event_le
    ordinary_time := (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans early.event_le))
    ordinary_lower := (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans early.event_le)))
    ordinary_upper := (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans early.event_le)))
    cap_top := le_max_left _ _
    cap_outlet_time := (le_max_right _ _).trans (le_max_right _ _)
    cap_top_pos := hCapTopPos
    top_successor_le := hFloor _ (by dsimp [floor]; omega)
    lookCutoff := lookCutoff
    look_top := (le_max_left _ _).trans ((le_max_left _ _).trans (le_max_right _ _))
    machine_slot := (le_max_left _ _).trans early.parking_le
    cap_slot := (le_max_right _ _).trans early.parking_le
    source_guard := (max_le (le_max_left _ _) ((le_max_right _ _).trans (le_max_right _ _))).trans (le_max_right _ _)
    machine_clearance := (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
    cap_clearance := (le_max_left _ _).trans ((le_max_right _ _).trans hCapGuard) |>.trans
      (show cap.capGuard ≤ srcGuard from (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
    physical_guard := hFloor _ (by dsimp [floor]; omega)
    reserve_guard := (le_max_right _ _).trans hReserveFloor
    cap_transverse := by rwa [hCapTransverseEq, hTermEq]
    cap_terminal_port := by rwa [hCapPortEq, hTermEq]
    cap_ordinary_wall := by rw [hCapPadEq]; exact hCapWall.trans hWall
    cap_run_wall := by rw [hCapPadEq, hRun]; exact hCapWall.trans ((le_max_right _ _).trans hRunSide)
    run_guard := le_rfl
    aperture_transverse := hTransverse
    aperture_rods := hRod
    machine_guard := (le_max_right _ _).trans hGuard
    stage_pos := hH
    stage_period := hHPeriod
    machine_needs := hNeeds
    machine_owned := hOwned scale hMachineScale hScalePhase
    machine_faces := hFaces
    machine_collars := hCollars scale hMachineScale
    machine_exterior := hExterior
    machine_center := ?_
    cap_counted := capCounted scale hCapScale hScalePhase
    cap_timed := hCapTimed
    cap_native := hCapNative
    cap_lookahead := hCapLook
    cap_raw_lookahead := lookahead
    cap_attached := hCapAttached
    cap_standalone := hCapStandalone
    ordinary_counted := hSourceCounted
    bottom_bootstrap := bootstrap
    compile := schedule }, rfl, rfl, rfl, (le_max_left _ _).trans ((le_max_left _ _).trans hScaleFloor)⟩
  intro physicalBound rawBound physicalCount sourceCount
  obtain ⟨B⟩ := centerCounted physicalBound rawBound physicalCount sourceCount
  exact ⟨B.raiseMinimum machine.terminalWidth (hTermEq ▸ hSpineTerminal), B.spine_le⟩

theorem TwoAxisCondition.exists_actualDirectionalMovieStartup_withRegistry_four
    {P : Finset (Box 4)} (hP : TwoAxisCondition P) (movie : Fin 4) (registryMinimum : ℕ) :
    ∃ D : ℕ, 0 < D ∧
    ∀ (M : ℕ+) (hM : ∀ Q ∈ P, ∀ j, (Q j : ℕ) ∣ (M : ℕ)), D ≤ (M : ℕ) →
    ∃ U : ActualDirectionalMovieStartup P M movie, U.registryMinimum = registryMinimum := by
  obtain ⟨D, hD, select⟩ := hP.exists_actualDirectionalMovieStartup_withPrerequisites_four movie
  refine ⟨D, hD, fun M hM hDM => ?_⟩
  obtain ⟨U, hRegistry, _, _, _⟩ := select M hM hDM ⟨registryMinimum, 0, 0, 0⟩ (Nat.zero_le _)
  exact ⟨U, hRegistry⟩

theorem TwoAxisCondition.exists_actualDirectionalMovieStartup_four
    {P : Finset (Box 4)} (hP : TwoAxisCondition P) (movie : Fin 4) :
    ∃ D : ℕ, 0 < D ∧
    ∀ (M : ℕ+) (hM : ∀ Q ∈ P, ∀ j, (Q j : ℕ) ∣ (M : ℕ)), D ≤ (M : ℕ) →
    Nonempty (ActualDirectionalMovieStartup P M movie) := by
  obtain ⟨D, hD, select⟩ := hP.exists_actualDirectionalMovieStartup_withRegistry_four movie 0
  refine ⟨D, hD, fun M hM hDM => ?_⟩
  obtain ⟨U, _⟩ := select M hM hDM
  exact ⟨U⟩

theorem ActualDirectionalMovieStartup.exterior_le_sourceGuard
    {P : Finset (Box 4)} {M : ℕ+} {movie : Fin 4}
    (U : ActualDirectionalMovieStartup P M movie)
    {physicalBound rawBound physicalCount sourceCount : ℕ}
    (budget : ParkedCollectorCenterBudget P M movie U.cutoff U.machine.terminalWidth U.capMinimum U.workingScale
      U.machine.rawBound U.machine.phasePad physicalBound rawBound physicalCount sourceCount U.kAxis U.oldFat U.oldClear) :
    U.machine.exteriorMinimum ≤ budget.numerics.sourceGuard := by
  have h := budget.numerics.source_short_wall
  rw [budget.numerics.loss_eq, middleCollectorLoss] at h
  have hp := U.exterior_pad
  omega

end ContinuousRectangleTilings
