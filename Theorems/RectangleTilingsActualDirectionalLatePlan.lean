import Theorems.RectangleTilingsActualDirectionalStartup
import Theorems.RectangleTilingsCollectedOrdinaryBirthDriver
import Theorems.RectangleTilingsActualCapEmitterCountWeakening
import Theorems.RectangleTilingsSelectedCapArrayStock
import Theorems.RectangleTilingsWideCapBudget

/-! Fix the exact capacities before selecting the centre budget and the
protected-run buffer. Read the resulting room and bank sizes into the
same schedule that will construct the literal outside worlds. -/

set_option autoImplicit false
set_option maxHeartbeats 50000000
set_option maxRecDepth 22500
noncomputable section

namespace ContinuousRectangleTilings

open ProjectedArray LiteralCohortTags
open scoped Classical

structure ActualDirectionalPlanRequests where
  bankMesh : ℕ+
  work : ℕ → ℕ
  work_mono : Monotone work
  room : ActualOutsideRoomFloors
  basePadding : ℕ
  sourceSpace : ℕ
  topGap : ℕ
  runGuard : ℕ
  runBuffer : ℕ
  ordinaryHeldGap : ℕ → ℕ
  ordinaryHeldDepth : ℕ → ℕ
  capAtlasGap : ℕ
  capAtlasDepth : ℕ
  extraStationary : ℕ
  extraCapNative : ℕ
  stationaryWidth : ℕ
  stationaryMinimum : ℕ
  stationaryGuard : ℕ
  far : ℕ

structure ActualDirectionalCountedSources (M : ℕ+) where
  ordinary : OrdinaryScalarInputs M
  ordinaryBound : ℕ
  capCoarse : ℕ
  capArrays : ℕ
  capPorts : ℕ

def ActualDirectionalCountedSources.sizing
    {M : ℕ+} (D : ActualDirectionalCountedSources M) (R : ActualDirectionalPlanRequests) (K : ℕ) :
    ActualOutsideMovieScalars where
  ordinaryPorts := 4 * K * max (2 * D.ordinaryBound) 2
  lowerPorts := 0
  upperPorts := D.capPorts
  ordinaryArrays := 2 * K * D.ordinary.arrayBound
  lowerArrays := 0
  upperArrays := D.capArrays
  collectorGap := 0
  basePadding := R.basePadding
  clearanceFloor := 0
  sizeFloor := 0
  work := R.work
  work_mono := R.work_mono

def ActualCapNativeAt {P : Finset (Box 4)} {M : ℕ+} {movie : Fin 4}
    (U : ActualDirectionalMovieStartup P M movie)
    (B0 reserveWidth coarse space width clearance ambient : ℕ) : Prop :=
  ∀ {ι : Type} [DecidableEq ι] {A : HalfOpenLatticeBox 4} {I : Finset ι} {B : ι → HalfOpenLatticeBox 4}
    {kind : ι → DirectionalHoleKind movie} {top length gap countBound maxWidth expansion a K : ℕ}
    {S : ScheduledDirectionalMovie P A I B movie M kind U.floor.bottom top length gap countBound maxWidth expansion a K}
    (W : ScheduledMovieRealization S),
    U.cap.nativeTop ≤ top → top < U.early.minimum → W.expansion = reserveWidth →
    (∀ j, (ambient : ℤ) ≤ A.upper j - A.lower j) →
    (∀ p ∈ I, DirectionalHoleAdmissible A (B p) movie M U.early.minimum B0 clearance (kind p)) →
    ((I : Set ι).Pairwise fun p q => (B p).SeparatedBy (B q) (clearance : ℤ)) →
    finiteRegionCharge P (A.finsetCells \ W.rawPhysical) = 0 →
    Nonempty (ScheduledMovieRealization.UpperCapCollars W U.cap.capPad coarse width U.cap.radius (space : ℤ))

structure ActualDirectionalMoviePlan
    {P : Finset (Box 4)} {M : ℕ+} {movie : Fin 4}
    (U : ActualDirectionalMovieStartup P M movie) (R : ActualDirectionalPlanRequests) (K B0 : ℕ) where
  D : ActualDirectionalCountedSources M
  ordinaryPhysical : D.ordinary.physicalMinimum = U.ordinaryMinimum
  ordinaryPeriod : D.ordinary.period = U.phase.period
  ordinaryScale : D.ordinary.scale = U.scale
  ordinaryReserve : D.ordinary.reserve = U.ordinaryReserve
  ordinaryCount : D.ordinary.maxPorts = K
  ordinaryMinimum : D.ordinary.minimum = U.phase.minimum
  ordinaryAperture : D.ordinary.aperture = U.phase.aperture
  ordinaryRadius : D.ordinary.sourceRadius = U.phase.sourceRadius
  ordinaryCutoff : D.ordinary.collarCutoff = U.phase.collarCutoff
  ordinaryNeed : D.ordinary.need = U.phase.need
  ordinaryGuard : D.ordinary.guard = (U.sourceGuard : ℤ)
  capCoarse_pos : 0 < D.capCoarse
  cap_array_budget : capArraySelectionBound M movie U.palette_period (2 * K + 3 + (M : ℕ)) ≤ D.capArrays
  cap_port_budget : capWidePortCount M (2 * K + 3 + (M : ℕ)) D.capArrays ≤ D.capPorts
  runGuard : ℕ
  runBuffer : ℕ
  runBuffer_pos : 0 < runBuffer
  baseMinimum : ℕ
  runExpansion : ℕ
  stationCount : ℕ
  stationWidth : ℕ
  stationMinimum : ℕ
  stationGuard : ℕ
  sourceSpace : ℕ
  additionalGap : ℕ
  machineArrayGap : ℕ
  cap : ActualCapLateScalars M
  capNativeGuard : 0 < cap.nativeGuard
  capSourceGap : 0 < cap.sourceGap
  capPositiveRoom : 0 < cap.positiveRoom
  capArrayGap : machineArrayGap ≤ cap.arrayGap
  capNativeGap : cap.nativeGuard ≤ cap.arrayGap
  capSpace : sourceSpace ≤ cap.space
  capGapSpace : cap.sourceGap ≤ cap.space
  capPadding : cap.space ≤ cap.eventPadding
  capPaddingPeriod : (M : ℕ) ∣ cap.eventPadding
  capWidth : ℕ
  capWidthPeriod : (M : ℕ) ∣ capWidth
  capClearance : ℕ
  capAmbient : ℕ
  lookWidth : ℕ
  lookWidth_period : (M : ℕ) ∣ lookWidth
  lookWidth_space : 2 * (cap.space : ℤ) ≤ (lookWidth : ℤ)
  lookReach : ℕ
  lookReach_eq : lookReach = max (capWidth + 4 * D.capCoarse + runExpansion)
    (max (B0 + 2 * lookWidth + (M : ℕ)) (runExpansion + lookWidth + 4 * D.capCoarse))
  lookClearance : ℕ
  lookAmbient : ℕ
  capNative : ActualCapNativeAt U B0 runExpansion D.capCoarse cap.space capWidth capClearance capAmbient
  far : ℕ
  farCap : U.cap.capPad ≤ far
  wideCap : CapWideLayout
  capFarRoom : ℕ
  capFarEmit : ActualCapEmitterFarCompiler P M movie U.cap.aperture U.cap.capPad (U.cap.capGuard : ℤ)
    U.cap.emitterTop U.cap.radius U.scale (2 * K + 3 + (M : ℕ)) D.capCoarse D.capArrays D.capPorts cap.arrayGap (cap.space : ℤ)
    far capFarRoom
  capPark : ActualCapPositiveParkingCompiler P M movie U.cap.minimumPort U.cap.minimumPhysical U.cap.rodMinimum
    U.cap.rawBound U.cap.minWidth U.cap.phasePad U.cap.clearance U.cap.separation U.cap.slotNeed
    (max runExpansion (U.scale * (M : ℕ))) (K + (D.sizing R K).arrayCount K + R.extraCapNative)
    ((D.sizing R K).bankCount U.early K) cap.nativeGuard cap.sourceGap cap.positiveRoom
  capParkFixed : ActualCapPositiveParkingCompilerWithFixed P M movie U.cap.minimumPort U.cap.minimumPhysical
    U.cap.rodMinimum U.cap.rawBound U.cap.minWidth U.cap.phasePad U.cap.clearance U.cap.separation U.cap.slotNeed
    (max runExpansion (U.scale * (M : ℕ))) (K + (D.sizing R K).arrayCount K + R.extraCapNative)
    ((D.sizing R K).bankCount U.early K) cap.nativeGuard cap.sourceGap cap.positiveRoom
  ordinaryFat : ℕ
  ordinaryClear : ℕ
  ordinaryFat_pos : 0 < ordinaryFat
  ordinaryClear_pos : 0 < ordinaryClear
  ordinaryArrayRequest : ℕ
  ordinary : OrdinaryLateScalars D.ordinary ordinaryFat ordinaryClear ordinaryArrayRequest stationMinimum stationGuard
  wideCap_eq : wideCap = CapWideLayout.choose M U.cap.aperture U.cap.capGuard ordinary.mesh cap.space far
    (2 * K + 3 + (M : ℕ)) D.capArrays D.capPorts (max cap.arrayGap cap.space)
    (max (capWideEarlyCutoff U.palette_twoAxis M U.palette_period U.cap_aperture_pos U.primitive_cap_outlet) lookReach)
  ordinaryCompile : ShoulderedScheduledEventAtScalars P movie M U.ordinaryWidth D.ordinary.minimum U.phase.lower
    U.phase.upper D.ordinary.aperture D.ordinary.guard D.ordinary.sourceRadius D.ordinary.collarCutoff
    D.ordinary.need D.ordinary.period D.ordinary.reserve D.ordinary.scale D.ordinary.nativeK D.ordinary.nativeFat
    D.ordinary.periodicFat D.ordinary.receiverK D.ordinary.receiverAperture D.ordinary.pad D.ordinary.fineT
    D.ordinary.maxPorts stationCount D.ordinary.arrayBound D.ordinary.regularFat D.ordinary.regularClear
    ordinary.packetGap ordinary.receiverDepth ordinary.chartFat D.ordinary.nativeGap D.ordinary.nativeDepth D.ordinaryBound
  rooms : ActualOutsideRoomFloors
  bankMesh : ℕ+
  bank_period_ordinary : ordinary.mesh ∣ (bankMesh : ℕ)
  bank_period_cap : D.capCoarse ∣ (bankMesh : ℕ)
  storedWidth : ℕ
  capHeldGap : ℕ
  cap_held_spacing : 2 * (max capHeldGap ordinary.mesh + ordinary.mesh) + 1 ≤ cap.arrayGap
  machine : ActualMovieMachinePlan P M bankMesh movie U.early U.machine (D.sizing R K) rooms
    K B0 U.scale U.cutoff U.capMinimum U.workingScale baseMinimum sourceSpace additionalGap U.kAxis U.oldFat U.oldClear
  lookahead : ActualCapRawLookaheadAt P M movie U.lookCutoff U.cap cap U.early.minimum B0 runExpansion
    D.capCoarse capWidth (machine.schedule.maxWidth K B0) (machine.schedule.collar K) U.floor.bottom
    (U.floor.top + (M : ℕ)) lookWidth lookClearance lookAmbient
  look_clearance : lookClearance ≤ machine.schedule.clearanceFloor
  look_ambient : lookAmbient ≤ machine.schedule.sizeFloor
  cap_look_reach : 2 * (max (capWidth + 4 * D.capCoarse + runExpansion)
    (max (B0 + 2 * lookWidth + (M : ℕ)) (runExpansion + lookWidth + 4 * D.capCoarse))) + 6 * D.capCoarse + 1 ≤
      machine.spatial.reserveGap
  cap_held_atlas_gap : 1 + 4 * ordinary.mesh + (max capHeldGap ordinary.mesh + ordinary.mesh) ≤ cap.space
  cap_run_atlas_gap : 1 + ordinary.registryGrowth U.registryMinimum runExpansion + 4 * ordinary.mesh ≤ cap.space
  cap_native_gap : ordinary.physicalNativeGap (machine.schedule.maxWidth K B0) stationWidth stationCount +
    4 * ordinary.mesh ≤ cap.space
  bank_local_gap : rooms.laneGap ≤ machine.spatial.bankGap
  park_slack : rooms.laneGap ≤ machine.spatial.slack
  park_width : U.machine.rawBound + (M : ℕ) + 2 * machine.spatial.slack ≤ machine.spatial.bankSide
  raw_atlas_width : U.machine.rawBound + 8 * ordinary.mesh ≤ machine.spatial.bankSide
  raw_atlas_ambient : U.machine.rawBound + 8 * ordinary.mesh + 1 ≤ machine.ambient
  station_count : stationCount = K + (D.sizing R K).arrayCount K + ActualOutsideMovieScalars.eventSlots K * (2 * K) +
    3 * (D.sizing R K).bankCount U.early K + D.capPorts + R.extraStationary
  station_width : stationWidth = ordinary.registryStationaryWidth U.registryMinimum runExpansion storedWidth
    (machine.spatial.bankSide + 2)
  station_mesh : U.registryMinimum ≤ ordinary.mesh
  held_ordinary_gap : R.ordinaryHeldGap D.ordinary.arrayBound ≤ ordinary.arrayGap
  held_ordinary_depth : R.ordinaryHeldDepth D.ordinary.arrayBound ≤ ordinary.mesh
  held_cap_gap : R.capAtlasGap ≤ capHeldGap
  held_cap_depth : R.capAtlasDepth ≤ ordinary.mesh
  held_ordinary_width : ordinary.mesh + 2 ≤ storedWidth
  held_cap_width : U.scale * (M : ℕ) + 2 * (max capHeldGap ordinary.mesh + ordinary.mesh) + 2 ≤ storedWidth
  held_cap_margin : max capHeldGap ordinary.mesh + ordinary.mesh ≤ rooms.roomMarginNeed machine.arrayGap
  bank_minimum_slack : U.bankMinimum ≤ machine.spatial.slack
  bank_minimum_side : U.bankMinimum ≤ machine.spatial.bankSide
  bank_minimum_ambient : U.bankMinimum ≤ machine.ambient
  bank_fat_margin : ordinary.chartFat ≤ machine.spatial.bankMargin
  ordinary_cap_source_gap : cap.sourceGap ≤ stationGuard
  machine_gap : machine.arrayGap = machineArrayGap
  machine_spine : machine.budget.spineMinimum ≤ U.spineMinimum
  guard_buffer : machine.budget.numerics.sourceGuard ≤ runBuffer
  early_guard_buffer : U.sourceGuard ≤ runBuffer
  early_guard_station : U.sourceGuard ≤ stationGuard
  guard_far : machine.budget.numerics.sourceGuard ≤ far
  guard_stock : machine.budget.numerics.sourceGuard ≤ stationGuard
  expansion_eq : machine.schedule.expansion B0 = runExpansion
  cap_event_gap : cap.eventMargin D.capCoarse ≤ machine.schedule.gap K
  cap_time_gap : U.cap.recodingHeight D.capPorts ((D.sizing R K).portsPerCell U.early K) ≤ machine.schedule.gap K
  cap_array_room : footprintPackingWidth M U.scale wideCap.arrayGap D.capArrays ≤ machine.side
  wide_cap_room_margin : 2 * wideCap.reach + cap.space ≤ rooms.roomMarginNeed machine.arrayGap
  wide_cap_reserve : 2 * wideCap.reach + 2 * cap.space ≤ machine.spatial.reserveGap
  wide_cap_wall : wideCap.reach + cap.space + far ≤ machine.spatial.outerMargin
  wide_cap_clearance : 2 * wideCap.reach + 2 * cap.space + runExpansion ≤ machine.schedule.clearanceFloor
  wide_cap_ambient : wideCap.spacing + 2 * wideCap.reach + 2 * cap.space ≤ machine.ambient
  wide_cap_room_margin_full : 2 * wideCap.reach + max cap.space wideCap.pairGap + 2 * cap.eventPadding ≤
    rooms.roomMarginNeed machine.arrayGap
  wide_cap_reserve_full : 2 * wideCap.reach + 2 * cap.space + 2 * lookReach + wideCap.pairGap ≤
    machine.spatial.reserveGap
  wide_cap_wall_full : wideCap.reach + cap.space + far + 1 ≤ machine.spatial.outerMargin
  wide_cap_clearance_full : 2 * wideCap.reach + 2 * cap.space + 2 * lookReach + wideCap.pairGap + runExpansion ≤
    machine.schedule.clearanceFloor
  wide_cap_crossing_clearance : machine.schedule.maxWidth K B0 + machine.schedule.collar K +
    U.floor.bottom + (U.floor.top + (M : ℕ)) ≤ machine.schedule.clearanceFloor
  wide_cap_ambient_full : 2 * (wideCap.reach + lookReach) + B0 + runExpansion + wideCap.spacing + 2 * cap.space ≤
    machine.ambient
  wide_cap_bank_margin : wideCap.reach + 1 ≤ machine.spatial.bankMargin
  wide_cap_bank_gap : 2 * wideCap.reach + max cap.space wideCap.pairGap + lookReach ≤ machine.spatial.bankGap
  wide_cap_lane_side : capWideEarlyCutoff U.palette_twoAxis M U.palette_period U.cap_aperture_pos U.primitive_cap_outlet ≤
    rooms.laneSide
  wide_cap_shoulder : max (capWideEarlyCutoff U.palette_twoAxis M U.palette_period U.cap_aperture_pos
    U.primitive_cap_outlet) lookReach ≤ wideCap.collarMargin
  wide_cap_core_pad : U.cap.capPad ≤ wideCap.coreWidth
  wide_cap_core_window : 2 * max U.cap.aperture wideCap.pairGap + 2 * U.cap.aperture + (M : ℕ) +
    endpointAvoidanceWidth D.capPorts M (wideCap.pairGap + U.cap.aperture + (M : ℕ)) ≤ wideCap.coreWidth
  wide_cap_collar_stock : 3 * max (max wideCap.pairGap cap.space) U.cap.aperture + 4 * U.cap.aperture +
    4 * (M : ℕ) ≤ wideCap.collarMargin
  wide_cap_array_pair : 2 * wideCap.reach + max cap.space wideCap.pairGap ≤ wideCap.arrayGap
  wide_cap_pair_legacy : lookReach ≤ wideCap.pairGap
  wide_cap_far_reach : 3 * far + 4 * (M : ℕ) ≤ wideCap.reach
  cap_side : capFarRoom ≤ machine.side
  cap_side_base : cap.roomSideFloor U.cap D.capCoarse ≤ machine.side
  ordinary_side : ordinary.roomWidth (machine.schedule.maxWidth K B0) stationWidth stationCount
    (rooms.roomMarginNeed machine.arrayGap) ≤ machine.side
  ordinary_array_native_gap : cap.nativeGuard ≤ ordinary.arrayGap
  ordinary_cap_array_gap : ordinary.arrayGap ≤ cap.arrayGap
  ordinary_room_gap : machine.arrayGap ≤ ordinary.arrayGap
  ordinary_inset : ordinary.inset ≤ (machine.spatial.outerMargin : ℤ)
  cap_room_margin : 4 * D.capCoarse ≤ machine.spatial.outerMargin
  cap_far_margin : far ≤ machine.spatial.outerMargin
  cap_ambient : cap.ambientFloorWithFar U.cap D.capCoarse far B0 capWidth runExpansion ≤ machine.ambient
  cap_event_margin : cap.eventMargin D.capCoarse ≤ rooms.roomMarginNeed machine.arrayGap
  cap_bank_margin : 4 * D.capCoarse + 1 ≤ machine.spatial.bankMargin
  cap_macro_margin : 4 * D.capCoarse + 1 + 5 * (bankMesh : ℕ) ≤ machine.spatial.bankMargin
  cap_macro_gap : 6 * D.capCoarse + 1 + max (capWidth + 4 * D.capCoarse + runExpansion)
    (max (B0 + 2 * lookWidth + (M : ℕ)) (runExpansion + lookWidth + 4 * D.capCoarse)) +
      2 * (5 * (bankMesh : ℕ)) ≤ machine.spatial.bankGap
  cap_macro_raw_clear : 1 + 4 * ordinary.mesh ≤ 5 * (bankMesh : ℕ)
  cap_space_floor : max (max U.cap.attachedTop U.cap.standaloneTop) (max U.cap.capPad D.capCoarse) ≤ cap.space
  cap_native_wall : cap.nativeGuard ≤ machine.spatial.outerMargin
  cap_native_reserve : cap.nativeGuard ≤ machine.spatial.reserveGap
  cap_run_pair_clear : U.cap.separation + 2 * runExpansion ≤ machine.schedule.clearanceFloor
  cap_run_native_clear : cap.sourceGap + runExpansion ≤ machine.schedule.clearanceFloor
  cap_native_clear : cap.nativeGuard ≤ machine.schedule.clearanceFloor
  cap_clear_bank : U.cap.clearance ≤ machine.spatial.bankMargin
  bank_stock_margin : max U.bankMinimum (max U.cap.clearance U.machine.clearance) ≤ machine.spatial.bankMargin
  physicalB0 : B0 ≤ runExpansion
  cap_space_reserve : 2 * cap.space ≤ machine.spatial.reserveGap
  cap_local_gap : cap.sourceGap ≤ rooms.laneGap
  cap_bank_gap : 6 * D.capCoarse + 1 ≤ machine.spatial.bankGap
  cap_placement_gap : cap.arrayGap ≤ rooms.roomMarginNeed machine.arrayGap
  native_clearance : capClearance ≤ machine.schedule.clearanceFloor
  native_ambient : capAmbient ≤ machine.schedule.sizeFloor
  ordinary_clearance : ordinary.physicalClearanceFloor (machine.schedule.maxWidth K B0) stationWidth stationCount
    (machine.schedule.maxWidth K B0) ≤ machine.schedule.clearanceFloor
  ordinary_ambient : ordinary.ambientWidthFloor (machine.schedule.maxWidth K B0) stationWidth stationCount ≤ machine.schedule.sizeFloor
  registry_clearance : ordinary.registryPhysicalClearance U.registryMinimum runExpansion storedWidth
    (machine.spatial.bankSide + 2) (machine.schedule.maxWidth K B0) stationCount (machine.schedule.maxWidth K B0)
    U.floor.bottom (U.floor.top + (M : ℕ)) ≤ machine.schedule.clearanceFloor
  registry_ambient : ordinary.registryAmbientWidth U.registryMinimum runExpansion storedWidth
    (machine.spatial.bankSide + 2) (machine.schedule.maxWidth K B0) stationCount ≤ machine.schedule.sizeFloor
  registry_reserve_gap : max (1 + ordinary.registryGrowth U.registryMinimum runExpansion)
    (ordinary.physicalNativeGap (machine.schedule.maxWidth K B0) stationWidth stationCount) ≤ machine.spatial.reserveGap
  registry_bank_gap : max (1 + ordinary.registryGrowth U.registryMinimum runExpansion)
    (ordinary.physicalNativeGap (machine.schedule.maxWidth K B0) stationWidth stationCount) ≤ machine.spatial.bankGap
  registry_gap : ordinary.physicalNativeGap (machine.schedule.maxWidth K B0) stationWidth stationCount + 2 ≤
    machine.spatial.reserveGap
  bootstrap_compile :
    (∃ S : RealizedMovieSizing U.early, baseMinimum ≤ S.basePadding ∧
      S.FillsScheduledMovie P movie K B0 U.runSideBound U.runPairGap U.runGroupBound runGuard runBuffer) →
    ∃ G L : ℕ, U.early.minimum ≤ G ∧ 0 < L ∧ DirectionalFillerAt P M movie U.early.minimum K B0 G L


theorem ActualDirectionalMovieStartup.choose_actualPlan
    {P : Finset (Box 4)} {M : ℕ+} {movie : Fin 4}
    (U : ActualDirectionalMovieStartup P M movie) (R : ActualDirectionalPlanRequests) (K B0 : ℕ) :
    Nonempty (ActualDirectionalMoviePlan U R K B0) := by
  obtain ⟨E, ordinaryBound, hPhysical, hPeriod, hScale, hReserve, hCount, hMinimum, hAperture,
    hRadius, hCutoff, hNeed, hGuard, selectOrdinary⟩ := U.ordinary_counted K
  let capCount := 2 * K + 3 + (M : ℕ)
  obtain ⟨capCoarse, originalArrays, originalPorts, hCoarse, selectCap⟩ := U.cap_counted capCount
  let capArrays := max originalArrays (capArraySelectionBound M movie U.palette_period capCount)
  let capPorts := max originalPorts (capWidePortCount M capCount capArrays)
  let D : ActualDirectionalCountedSources M := ⟨E, ordinaryBound, capCoarse, capArrays, capPorts⟩
  let F := D.sizing R K
  let physicalBound := max B0 (U.scale * (M : ℕ))
  obtain ⟨tracks, exports, selectOwned⟩ := U.machine_owned (F.arrayCount K)
  let centerSources := F.collectorSourceCount U.early K exports
  obtain ⟨center, hSpine⟩ := U.machine_center physicalBound U.machine.rawBound (K + tracks) centerSources
  let guard := center.numerics.sourceGuard
  let runGuard := max U.sourceGuard R.runGuard
  let runBuffer := max 1 (max R.runBuffer (max U.sourceGuard guard))
  have hRunBuffer : 0 < runBuffer := Nat.zero_lt_one.trans_le (le_max_left _ _)
  obtain ⟨baseMinimum, compile⟩ := U.compile K B0 runGuard runBuffer hRunBuffer
  let reserveWidth := B0 + 2 * max U.early.padding (max baseMinimum R.basePadding) + (M : ℕ)
  let sourceSpace := max R.sourceSpace guard
  obtain ⟨collars, hCG, hCW, hCH, hCS, solveCollars⟩ := U.machine_collars physicalBound (K + tracks) centerSources tracks
  let trackSpace := max sourceSpace (max guard (max collars.sourceGap.toNat collars.roomGap))
  have hGuardSpace : guard ≤ trackSpace := (le_max_left _ _).trans (le_max_right _ _)
  have hZero : collars.roomGap ≤ trackSpace :=
    (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hCollarSpace : collars.sourceGap ≤ (trackSpace : ℤ) := by
    have hh : collars.sourceGap.toNat ≤ trackSpace :=
      (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
    exact by omega
  obtain ⟨arrayGap, arrayRoom, solveOwned⟩ := selectOwned trackSpace
  let capNativeCount := K + F.arrayCount K + R.extraCapNative
  let capPhysical := max reserveWidth (U.scale * (M : ℕ))
  obtain ⟨capNativeGuard, capSourceGap, _, _, _, _, selectCap⟩ :=
    selectCap capPhysical capNativeCount (F.bankCount U.early K)
  let stationCount := K + F.arrayCount K + ActualOutsideMovieScalars.eventSlots K * (2 * K) +
    3 * F.bankCount U.early K + capPorts + R.extraStationary
  let stationMinimum := max U.registryMinimum (max R.stationaryMinimum (max U.machine.exteriorMinimum
    (max (R.ordinaryHeldDepth E.arrayBound) R.capAtlasDepth)))
  let stationGuard := max R.stationaryGuard (max capSourceGap (max U.sourceGuard guard))
  let ordinaryArrayRequest := max arrayGap (max capNativeGuard (R.ordinaryHeldGap E.arrayBound))
  obtain ⟨ofat, oclear, hOF, hOC, selectOrdinary⟩ := selectOrdinary stationCount
  obtain ⟨Lo, solveOrdinary⟩ := selectOrdinary ordinaryArrayRequest stationMinimum stationGuard
  have hMeshPos : 0 < Lo.mesh := hOF.trans_le (Lo.hChart.trans Lo.hMeshChart)
  let bankMesh : ℕ+ := ⟨(R.bankMesh : ℕ) * Lo.mesh * capCoarse,
    Nat.mul_pos (Nat.mul_pos R.bankMesh.pos hMeshPos) hCoarse⟩
  have hBankOrdinary : Lo.mesh ∣ (bankMesh : ℕ) :=
    (dvd_mul_left Lo.mesh (R.bankMesh : ℕ)).trans (dvd_mul_right _ _)
  have hBankCap : capCoarse ∣ (bankMesh : ℕ) := dvd_mul_left _ _
  let localGap := max R.room.laneGap (max capSourceGap stationGuard)
  let localSlack := max R.room.bankSlack U.bankMinimum
  let earlyCutoff := capWideEarlyCutoff U.palette_twoAxis M U.palette_period U.cap_aperture_pos U.primitive_cap_outlet
  let laneSide := max (max R.room.laneSide earlyCutoff) (U.machine.rawBound + 8)
  let bankSide := (bankMesh : ℕ) * (max laneSide (U.machine.rawBound + (M : ℕ) +
    2 * max localSlack localGap) + 1)
  let capHeldGap := max R.capAtlasGap (max capNativeGuard Lo.arrayGap)
  let capHeldInset := max capHeldGap Lo.mesh + Lo.mesh
  let storedWidth := max R.stationaryWidth (max (Lo.mesh + 2) (U.scale * (M : ℕ) + 2 * capHeldInset + 2))
  let stationWidth := Lo.registryStationaryWidth U.registryMinimum reserveWidth storedWidth (bankSide + 2)
  let maxWidth := eventClusterWorkBound B0
    (U.early.padding + max 1 (F.portsPerCell U.early K) * U.early.slot) M R.work (3 * K)
  let nativeGap := Lo.physicalNativeGap maxWidth stationWidth stationCount
  let capGapRequest := max arrayGap (2 * capHeldInset + 1)
  let registryRunGap := 1 + Lo.registryGrowth U.registryMinimum reserveWidth
  let capSpaceRequest := max sourceSpace
    (max (max (max U.cap.attachedTop U.cap.standaloneTop) (max U.cap.capPad capCoarse))
      (max (nativeGap + capHeldInset + 2) (nativeGap + 4 * Lo.mesh)))
  let capAtlasRequest := max (registryRunGap + 4 * Lo.mesh) (1 + 4 * Lo.mesh + capHeldInset)
  obtain ⟨Lc, hCNativeEq, hCSourceEq, _, hCng, hCsg, hCroom, hCArr, hCnative, hCspaceCombined, hCsource, hCpad, hCpadPer,
    _, hCPark, hCParkFixed, selectFar⟩ := selectCap capGapRequest (max capSpaceRequest capAtlasRequest)
  have hCspace : capSpaceRequest ≤ Lc.space := (le_max_left _ _).trans hCspaceCombined
  let far := max U.cap.capPad (max R.far guard)
  have hCapFar : U.cap.capPad ≤ far := le_max_left _ _
  obtain ⟨farRoom, solveFar⟩ := selectFar far hCapFar
  obtain ⟨capWidth, capClear, capAmb, hCapWidth, _, _, solveNative⟩ :=
    U.cap_native U.early.minimum B0 reserveWidth capCoarse (Lc.space : ℤ) (Int.natCast_nonneg _)
  let recodingHeight := max 1 (F.portsPerCell U.early K) * U.early.slot
  obtain ⟨lookWidth, lookClear, lookAmb, hLookWidth, hLookSpace, _, _, solveLookahead⟩ :=
    U.cap_raw_lookahead U.cap Lc U.early.minimum B0 reserveWidth capCoarse capWidth maxWidth recodingHeight
      U.floor.bottom (U.floor.top + (M : ℕ))
  let lookReach := max (capWidth + 4 * capCoarse + reserveWidth)
    (max (B0 + 2 * lookWidth + (M : ℕ)) (reserveWidth + lookWidth + 4 * capCoarse))
  let wideCap := CapWideLayout.choose M U.cap.aperture U.cap.capGuard Lo.mesh Lc.space far capCount capArrays capPorts
    (max Lc.arrayGap Lc.space) (max earlyCutoff lookReach)
  let wideArrayRoom := footprintPackingWidth M U.scale wideCap.arrayGap capArrays
  let wideRoomMargin := 2 * wideCap.reach + max Lc.space wideCap.pairGap + 2 * Lc.eventPadding
  let wideReserve := 2 * wideCap.reach + 2 * Lc.space + 2 * lookReach + wideCap.pairGap
  let wideWall := wideCap.reach + Lc.space + far + 1
  let wideCrossClear := maxWidth + recodingHeight + U.floor.bottom + (U.floor.top + (M : ℕ))
  let wideClear := max (wideReserve + reserveWidth) wideCrossClear
  let wideAmbient := 2 * (wideCap.reach + lookReach) + B0 + reserveWidth + wideCap.spacing + 2 * Lc.space
  let capAmbient := Lc.ambientFloorWithFar U.cap capCoarse far B0 capWidth reserveWidth
  let ordinaryAmbient := Lo.registryAmbientWidth U.registryMinimum reserveWidth storedWidth (bankSide + 2) maxWidth stationCount
  let ordinaryClearance := Lo.registryPhysicalClearance U.registryMinimum reserveWidth storedWidth
    (bankSide + 2) maxWidth stationCount maxWidth U.floor.bottom (U.floor.top + (M : ℕ))
  let additionalGap := max R.topGap
    (max (Lc.eventMargin capCoarse) (U.cap.recodingHeight capPorts (F.portsPerCell U.early K)))
  let margin := max (max R.room.roomMargin wideRoomMargin) (max (Lc.eventMargin capCoarse) (max Lc.arrayGap (max Lo.arrayGap stationGuard)))
  let registryNeed := max registryRunGap (nativeGap + 2)
  let reserveLocal := max Lc.nativeGuard (max (2 * Lc.space) (max stationGuard registryNeed))
  let macroPad := 5 * (bankMesh : ℕ)
  let reservePolicy := max (2 * lookReach + 6 * capCoarse + 1 + 2 * macroPad)
    (max (6 * capCoarse + 1) reserveLocal)
  let reserveGap := max (max R.room.reserveGap wideReserve) reservePolicy
  let outer := max (max R.room.outerMargin wideWall) (max far (max (4 * capCoarse) (max Lc.nativeGuard Lo.inset.toNat)))
  let runClear := max (U.cap.separation + 2 * reserveWidth) (Lc.sourceGap + reserveWidth)
  let laneMargin := max (max R.room.laneMargin (wideCap.reach + 1)) (max (max U.bankMinimum (max U.cap.clearance U.machine.clearance))
    (max (4 * Lo.mesh + stationGuard) (4 * capCoarse + 1)))
  let room : ActualOutsideRoomFloors := {
    endpointSide := max (max R.room.endpointSide wideArrayRoom)
      (max (max farRoom (Lc.roomSideFloor U.cap capCoarse)) (Lo.roomWidth maxWidth stationWidth stationCount margin))
    machineSide := R.room.machineSide
    roomMargin := margin
    laneSide := laneSide
    laneGap := localGap
    laneMargin := laneMargin + macroPad
    outerMargin := outer
    reserveGap := reserveGap
    ambient := max (max (max (max R.room.ambient wideAmbient) U.bankMinimum) (U.machine.rawBound + 8 * Lo.mesh + 1)) (max (max capAmbient (max capAmb lookAmb)) ordinaryAmbient)
    clearance := max (max (max R.room.clearance wideClear) runClear) (max (max (max capClear lookClear) ordinaryClearance) (max Lc.nativeGuard stationGuard))
    bankSlack := localSlack }
  obtain ⟨machine, _, _, hGap, _, hBudgetGuard, hBudgetSpine⟩ :=
    ActualMovieMachinePlan.choose_with_selectedStages bankMesh U.early U.machine F room K B0 U.scale U.cutoff
      U.capMinimum U.workingScale baseMinimum sourceSpace additionalGap U.kAxis U.oldFat U.oldClear
      U.stage_pos U.stage_period tracks exports U.machine_faces U.machine_exterior center collars hCG hCW hCH hCS
      solveCollars trackSpace arrayGap arrayRoom (le_max_left _ _) hGuardSpace hCollarSpace hZero solveOwned
  have hWidthEq : machine.schedule.maxWidth K B0 = maxWidth := by
    unfold RealizedMovieSizing.maxWidth RealizedMovieSizing.collar
    rw [← machine.scheduleSources, machine.scheduleWork]
    rfl
  have hRecodingEq : machine.schedule.collar K = recodingHeight := by
    unfold RealizedMovieSizing.collar
    rw [← machine.scheduleSources]
  have hExpansionEq : machine.schedule.expansion B0 = reserveWidth := by
    unfold RealizedMovieSizing.expansion
    rw [machine.schedulePadding]
    rfl
  have hRoomMargin : room.roomMarginNeed machine.arrayGap = margin := by
    unfold ActualOutsideRoomFloors.roomMarginNeed
    rw [hGap]
    exact max_eq_left (((le_max_left _ _).trans hCArr).trans ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))))
  have hOut : outer ≤ machine.spatial.outerMargin := by
    rw [machine.spatial_eq]
    exact le_max_left _ _
  have hRoomSide : room.endpointSide ≤ machine.side :=
    (le_max_left _ _).trans machine.sideLarge
  have hRoomFloors := ActualMachineGridBankScalars.choose_ambient_bounds M bankMesh U.machine machine.collars room
    B0 machine.width machine.depth machine.exteriorFat machine.exteriorClearance machine.budget.numerics.sourceGuard
    machine.budget.numerics.ambientMinimum
  rw [← machine.spatial_eq] at hRoomFloors
  have hRoomAmbient := hRoomFloors.1.trans machine.ambientGeometry
  have hRoomClear := hRoomFloors.2.2.2.2.2.2.1.trans machine.scheduleClearance
  have hInset : Lo.inset ≤ (machine.spatial.outerMargin : ℤ) := by
    have h : Lo.inset.toNat ≤ machine.spatial.outerMargin :=
      (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hOut)))
    have h' := Int.ofNat_le.mpr h
    omega
  have hBankWidth := ActualMachineGridBankScalars.choose_lane_width M bankMesh U.machine machine.collars room B0
    machine.width machine.depth machine.exteriorFat machine.exteriorClearance machine.budget.numerics.sourceGuard
    machine.budget.numerics.ambientMinimum
  have hBankBounds := ActualMachineGridBankScalars.choose_bank_bounds M bankMesh U.machine machine.collars room B0
    machine.width machine.depth machine.exteriorFat machine.exteriorClearance machine.budget.numerics.sourceGuard
    machine.budget.numerics.ambientMinimum
  rw [← machine.spatial_eq] at hBankWidth hBankBounds
  have hBankWidth' : machine.spatial.bankSide = bankSide := hBankWidth.2
  have hRawCapWidth : U.machine.rawBound + 8 * Lo.mesh ≤ bankSide := by
    have hMeshBank : Lo.mesh ≤ (bankMesh : ℕ) := Nat.le_of_dvd bankMesh.pos hBankOrdinary
    have hLaneSide : U.machine.rawBound + 8 ≤ laneSide := le_max_right _ _
    have hIn : U.machine.rawBound + 8 ≤ max laneSide
        (U.machine.rawBound + (M : ℕ) + 2 * max localSlack localGap) + 1 :=
      hLaneSide.trans ((le_max_left _ _).trans (Nat.le_succ _))
    calc
      U.machine.rawBound + 8 * Lo.mesh ≤ Lo.mesh * (U.machine.rawBound + 8) := by
        rw [Nat.mul_add, Nat.mul_comm Lo.mesh 8]
        exact Nat.add_le_add_right (Nat.le_mul_of_pos_left _ hMeshPos) _
      _ ≤ bankSide := Nat.mul_le_mul hMeshBank hIn
  have hReservePolicy : reservePolicy ≤ machine.spatial.reserveGap := by
    rw [machine.spatial_eq]
    exact (le_max_right _ _).trans (le_max_left _ _)
  have hReserveLocal : reserveLocal ≤ machine.spatial.reserveGap :=
    (le_max_right _ _).trans ((le_max_right _ _).trans hReservePolicy)
  have hRegistryNeed : registryNeed ≤ machine.spatial.reserveGap :=
    (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hReserveLocal))
  have hRegistryGap : nativeGap + 2 ≤ machine.spatial.reserveGap := (le_max_right _ _).trans hRegistryNeed
  have hFullRegistryGap : max registryRunGap nativeGap ≤ machine.spatial.reserveGap :=
    (max_le_max le_rfl (Nat.le_add_right _ _)).trans hRegistryNeed
  have hRegistryClearance : ordinaryClearance ≤ machine.schedule.clearanceFloor :=
    (le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans hRoomClear))
  have hRegistryAmbient : ordinaryAmbient ≤ machine.schedule.sizeFloor :=
    (le_max_right _ _).trans ((le_max_right _ _).trans (hRoomAmbient.trans machine.scheduleAmbient))
  have hLocalGap : localGap ≤ machine.spatial.bankGap := by
    rw [machine.spatial_eq]
    exact le_max_left _ _
  have hMinSlack : U.bankMinimum ≤ machine.spatial.slack :=
    by rw [hBankWidth.1]; exact (le_max_right _ _).trans (le_max_left _ _)
  have hSlackSize : machine.spatial.slack ≤ machine.spatial.bankSide :=
    (by omega : machine.spatial.slack ≤ U.machine.rawBound + (M : ℕ) + 2 * machine.spatial.slack).trans hBankBounds.2.2.1
  have hChartMesh : Lo.chartFat ≤ Lo.mesh := Lo.hMeshChart
  have hChartMargin : Lo.chartFat ≤ machine.spatial.bankMargin := by
    rw [machine.spatial_eq]
    have hLane : 4 * Lo.mesh + stationGuard ≤ laneMargin :=
      (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
    exact (hChartMesh.trans (by omega : Lo.mesh ≤ 4 * Lo.mesh + stationGuard)).trans
      (hLane.trans ((Nat.le_add_right _ _).trans (le_max_left _ _)))
  have hStockMargin : max U.bankMinimum (max U.cap.clearance U.machine.clearance) ≤ machine.spatial.bankMargin := by
    rw [machine.spatial_eq]
    have hLane : max U.bankMinimum (max U.cap.clearance U.machine.clearance) ≤ laneMargin :=
      (le_max_left _ _).trans (le_max_right _ _)
    exact hLane.trans ((Nat.le_add_right _ _).trans (le_max_left _ _))
  have hMacroMargin : 4 * capCoarse + 1 + macroPad ≤ machine.spatial.bankMargin := by
    rw [machine.spatial_eq]
    have hLane : 4 * capCoarse + 1 ≤ laneMargin :=
      (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
    exact (Nat.add_le_add_right hLane _).trans (le_max_left _ _)
  have hWideRoom : wideRoomMargin ≤ room.roomMarginNeed machine.arrayGap := by
    rw [hRoomMargin]
    exact (le_max_right _ _).trans (le_max_left _ _)
  have hWideReserve : wideReserve ≤ machine.spatial.reserveGap := by
    rw [machine.spatial_eq]
    exact (le_max_right _ _).trans ((le_max_left _ _).trans (le_max_left _ _))
  have hWideWall : wideWall ≤ machine.spatial.outerMargin :=
    (le_max_right _ _).trans ((le_max_left _ _).trans hOut)
  have hWideClear : wideClear ≤ machine.schedule.clearanceFloor :=
    (le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_left _ _).trans hRoomClear))
  have hWideAmbient : wideAmbient ≤ machine.ambient :=
    (le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_left _ _).trans
      ((le_max_left _ _).trans hRoomAmbient)))
  have hWideInterfaces := CapWideLayout.choose_interface_bounds M U.cap.aperture U.cap.capGuard Lo.mesh Lc.space far
    capCount capArrays capPorts (max Lc.arrayGap Lc.space) (max earlyCutoff lookReach)
  have hWideReach := CapWideLayout.choose_reach_bounds M U.cap.aperture U.cap.capGuard Lo.mesh Lc.space far
    capCount capArrays capPorts (max Lc.arrayGap Lc.space) (max earlyCutoff lookReach)
  exact ⟨{
    D := D
    ordinaryPhysical := hPhysical
    ordinaryPeriod := hPeriod
    ordinaryScale := hScale
    ordinaryReserve := hReserve
    ordinaryCount := hCount
    ordinaryMinimum := hMinimum
    ordinaryAperture := hAperture
    ordinaryRadius := hRadius
    ordinaryCutoff := hCutoff
    ordinaryNeed := hNeed
    ordinaryGuard := hGuard
    capCoarse_pos := hCoarse
    cap_array_budget := le_max_right _ _
    cap_port_budget := le_max_right _ _
    runGuard := runGuard
    runBuffer := runBuffer
    runBuffer_pos := hRunBuffer
    baseMinimum := baseMinimum
    runExpansion := reserveWidth
    stationCount := stationCount
    stationWidth := stationWidth
    stationMinimum := stationMinimum
    stationGuard := stationGuard
    sourceSpace := sourceSpace
    additionalGap := additionalGap
    machineArrayGap := arrayGap
    cap := Lc
    capNativeGuard := hCng
    capSourceGap := hCsg
    capPositiveRoom := hCroom
    capArrayGap := (le_max_left _ _).trans hCArr
    capNativeGap := hCnative
    capSpace := (le_max_left _ _).trans hCspace
    capGapSpace := hCsource
    capPadding := hCpad
    capPaddingPeriod := hCpadPer
    capWidth := capWidth
    capWidthPeriod := hCapWidth
    capClearance := capClear
    capAmbient := capAmb
    lookWidth := lookWidth
    lookWidth_period := hLookWidth
    lookWidth_space := hLookSpace
    lookReach := lookReach
    lookReach_eq := rfl
    lookClearance := lookClear
    lookAmbient := lookAmb
    capNative := solveNative
    far := far
    farCap := hCapFar
    wideCap := wideCap
    capFarRoom := farRoom
    capFarEmit := solveFar.weakenBounds (le_max_left _ _) (le_max_left _ _)
    capPark := hCPark
    capParkFixed := hCParkFixed
    ordinaryFat := ofat
    ordinaryClear := oclear
    ordinaryFat_pos := hOF
    ordinaryClear_pos := hOC
    ordinaryArrayRequest := ordinaryArrayRequest
    ordinary := Lo
    wideCap_eq := rfl
    ordinaryCompile := solveOrdinary
    rooms := room
    bankMesh := bankMesh
    bank_period_ordinary := hBankOrdinary
    bank_period_cap := hBankCap
    storedWidth := storedWidth
    capHeldGap := capHeldGap
    cap_held_spacing := (le_max_right _ _).trans hCArr
    machine := machine
    lookahead := by rw [hWidthEq, hRecodingEq]; exact solveLookahead
    look_clearance := (le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_left _ _).trans
      ((le_max_right _ _).trans hRoomClear)))
    look_ambient := (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_left _ _).trans
      ((le_max_right _ _).trans (hRoomAmbient.trans machine.scheduleAmbient))))
    cap_look_reach := (Nat.le_add_right _ _).trans ((le_max_left _ _).trans hReservePolicy)
    cap_held_atlas_gap := (le_max_right _ _).trans ((le_max_right _ _).trans hCspaceCombined)
    cap_run_atlas_gap := (le_max_left _ _).trans ((le_max_right _ _).trans hCspaceCombined)
    cap_native_gap := by
      rw [hWidthEq]
      exact (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hCspace))
    bank_local_gap := hLocalGap
    park_slack := hBankBounds.2.2.2.1
    park_width := hBankBounds.2.2.1
    raw_atlas_width := hBankWidth'.symm ▸ hRawCapWidth
    raw_atlas_ambient := (le_max_right _ _).trans ((le_max_left _ _).trans hRoomAmbient)
    station_count := rfl
    station_width := by rw [hBankWidth']
    station_mesh := (le_max_left _ _).trans Lo.hMeshStationary
    held_ordinary_gap := (le_max_right _ _).trans ((le_max_right _ _).trans Lo.hRequestedGap)
    held_ordinary_depth := (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans
      ((le_max_right _ _).trans Lo.hMeshStationary)))
    held_cap_gap := le_max_left _ _
    held_cap_depth := (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans
      ((le_max_right _ _).trans Lo.hMeshStationary)))
    held_ordinary_width := (le_max_left _ _).trans (le_max_right _ _)
    held_cap_width := (le_max_right _ _).trans (le_max_right _ _)
    held_cap_margin := by
      rw [hRoomMargin]
      exact (by omega : capHeldInset ≤ 2 * capHeldInset + 1).trans
        ((le_max_right _ _).trans (hCArr.trans ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))))
    bank_minimum_slack := hMinSlack
    bank_minimum_side := hMinSlack.trans hSlackSize
    bank_minimum_ambient := (le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_left _ _).trans hRoomAmbient))
    bank_fat_margin := hChartMargin
    ordinary_cap_source_gap := by rw [hCSourceEq]; exact (le_max_left _ _).trans (le_max_right _ _)
    machine_gap := hGap
    machine_spine := hBudgetSpine.trans_le hSpine
    guard_buffer := hBudgetGuard.trans_le ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
    early_guard_buffer := (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
    early_guard_station := (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
    guard_far := hBudgetGuard.trans_le ((le_max_right _ _).trans (le_max_right _ _))
    guard_stock := hBudgetGuard.trans_le ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
    expansion_eq := hExpansionEq
    cap_event_gap := (le_max_left _ _).trans ((le_max_right _ _).trans machine.scheduleGap)
    cap_time_gap := (le_max_right _ _).trans ((le_max_right _ _).trans machine.scheduleGap)
    cap_array_room := (le_max_right _ _).trans ((le_max_left _ _).trans hRoomSide)
    wide_cap_room_margin :=
      (show 2 * wideCap.reach + Lc.space ≤ wideRoomMargin from by
        have hs : Lc.space ≤ max Lc.space wideCap.pairGap := le_max_left _ _
        dsimp only [wideRoomMargin]
        omega).trans hWideRoom
    wide_cap_reserve := (show 2 * wideCap.reach + 2 * Lc.space ≤ wideReserve from by
      dsimp only [wideReserve]; omega).trans hWideReserve
    wide_cap_wall := (Nat.le_succ _).trans hWideWall
    wide_cap_clearance := (show 2 * wideCap.reach + 2 * Lc.space + reserveWidth ≤ wideReserve + reserveWidth from by
      dsimp only [wideReserve]; omega).trans ((le_max_left _ _).trans hWideClear)
    wide_cap_ambient := (show wideCap.spacing + 2 * wideCap.reach + 2 * Lc.space ≤ wideAmbient from by
      dsimp only [wideAmbient]; omega).trans hWideAmbient
    wide_cap_room_margin_full := hWideRoom
    wide_cap_reserve_full := hWideReserve
    wide_cap_wall_full := hWideWall
    wide_cap_clearance_full := (le_max_left _ _).trans hWideClear
    wide_cap_crossing_clearance := by
      rw [hWidthEq, hRecodingEq]
      exact (le_max_right _ _).trans hWideClear
    wide_cap_ambient_full := hWideAmbient
    wide_cap_bank_margin := by
      rw [machine.spatial_eq]
      exact (le_max_right _ _).trans ((le_max_left _ _).trans ((Nat.le_add_right _ _).trans (le_max_left _ _)))
    wide_cap_bank_gap := by
      have hs : max Lc.space wideCap.pairGap ≤ Lc.space + wideCap.pairGap :=
        max_le (Nat.le_add_right _ _) (Nat.le_add_left _ _)
      exact (show 2 * wideCap.reach + max Lc.space wideCap.pairGap + lookReach ≤ wideReserve from by
        dsimp only [wideReserve]; omega).trans (hWideReserve.trans hBankBounds.2.2.2.2.1)
    wide_cap_lane_side := (le_max_right _ _).trans (le_max_left _ _)
    wide_cap_shoulder := hWideInterfaces.2.2.1
    wide_cap_core_pad := hCapFar.trans hWideInterfaces.1
    wide_cap_core_window := hWideInterfaces.2.1
    wide_cap_collar_stock := hWideInterfaces.2.2.2
    wide_cap_array_pair := CapWideLayout.choose_array_pair M U.cap.aperture U.cap.capGuard Lo.mesh Lc.space far
      capCount capArrays capPorts Lc.arrayGap (max earlyCutoff lookReach)
    wide_cap_pair_legacy := (le_max_right _ _).trans hWideReach.1
    wide_cap_far_reach := hWideReach.2
    cap_side := (le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans hRoomSide))
    cap_side_base := (le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans hRoomSide))
    ordinary_side := by
      rw [hWidthEq, hRoomMargin]
      exact (le_max_right _ _).trans ((le_max_right _ _).trans hRoomSide)
    ordinary_array_native_gap := by
      rw [hCNativeEq]
      exact (le_max_left _ _).trans ((le_max_right _ _).trans Lo.hRequestedGap)
    ordinary_cap_array_gap := by
      have hLo : Lo.arrayGap ≤ capHeldGap := (le_max_right _ _).trans (le_max_right _ _)
      exact hLo.trans ((le_max_left _ _).trans ((Nat.le_add_right _ _).trans
        ((by omega : capHeldInset ≤ 2 * capHeldInset + 1).trans ((le_max_right _ _).trans hCArr))))
    ordinary_room_gap := hGap.trans_le ((le_max_left _ _).trans Lo.hRequestedGap)
    ordinary_inset := hInset
    cap_room_margin := (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hOut))
    cap_far_margin := (le_max_left _ _).trans ((le_max_right _ _).trans hOut)
    cap_ambient := (le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans hRoomAmbient))
    cap_event_margin := hRoomMargin.symm ▸ (le_max_left _ _).trans (le_max_right _ _)
    cap_bank_margin := (Nat.le_add_right _ _).trans hMacroMargin
    cap_macro_margin := hMacroMargin
    cap_macro_gap := by
      have hr : 6 * capCoarse + 1 + lookReach + 2 * macroPad ≤
          2 * lookReach + 6 * capCoarse + 1 + 2 * macroPad := by omega
      exact hr.trans ((le_max_left _ _).trans (hReservePolicy.trans hBankBounds.2.2.2.2.1))
    cap_macro_raw_clear := by
      have hm := Nat.le_of_dvd bankMesh.pos hBankOrdinary
      have hb := bankMesh.pos
      omega
    cap_space_floor := (le_max_left _ _).trans ((le_max_right _ _).trans hCspace)
    cap_native_wall := (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans
      ((le_max_right _ _).trans hOut)))
    cap_native_reserve := (le_max_left _ _).trans hReserveLocal
    cap_run_pair_clear := (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_left _ _).trans hRoomClear))
    cap_run_native_clear := (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_left _ _).trans hRoomClear))
    cap_native_clear := (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hRoomClear))
    cap_clear_bank := (le_max_left _ _).trans ((le_max_right _ _).trans hStockMargin)
    bank_stock_margin := hStockMargin
    physicalB0 := by dsimp only [reserveWidth]; omega
    cap_space_reserve := (le_max_left _ _).trans ((le_max_right _ _).trans hReserveLocal)
    cap_local_gap := by
      rw [hCSourceEq]
      exact (le_max_left _ _).trans (le_max_right _ _)
    cap_bank_gap := (le_max_left _ _).trans ((le_max_right _ _).trans (hReservePolicy.trans hBankBounds.2.2.2.2.1))
    cap_placement_gap := hRoomMargin.symm ▸ (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
    native_clearance := (le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_left _ _).trans
      ((le_max_right _ _).trans hRoomClear)))
    native_ambient := (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_left _ _).trans
      ((le_max_right _ _).trans (hRoomAmbient.trans machine.scheduleAmbient))))
    ordinary_clearance := by
      rw [hWidthEq]
      apply le_trans _ hRegistryClearance
      exact (Nat.le_add_right _ _).trans ((Nat.le_add_right _ _).trans
        ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _)))
    ordinary_ambient := by
      rw [hWidthEq]
      apply le_trans _ hRegistryAmbient
      exact (Nat.le_add_right _ _).trans (Nat.le_add_right _ _)
    registry_clearance := by rwa [hBankWidth', hWidthEq]
    registry_ambient := by rwa [hBankWidth', hWidthEq]
    registry_reserve_gap := by rw [hWidthEq]; exact hFullRegistryGap
    registry_bank_gap := by
      rw [hWidthEq]
      exact hFullRegistryGap.trans hBankBounds.2.2.2.2.1
    registry_gap := by rwa [hWidthEq]
    bootstrap_compile := compile }⟩

theorem ActualDirectionalMoviePlan.atlas_inventory_bound
    {P : Finset (Box 4)} {M : ℕ+} {movie : Fin 4}
    {U : ActualDirectionalMovieStartup P M movie} {R : ActualDirectionalPlanRequests} {K B0 : ℕ}
    (L : ActualDirectionalMoviePlan U R K B0) {native cap ordinary bank : ℕ}
    (hNative : native ≤ K) (hCap : cap ≤ (L.D.sizing R K).arrayCount K)
    (hOrdinary : ordinary ≤ ActualOutsideMovieScalars.eventSlots K * (2 * K))
    (hBank : bank ≤ 3 * (L.D.sizing R K).bankCount U.early K) :
    native + (cap + ordinary) + bank ≤ L.stationCount := by
  rw [L.station_count, ← Nat.add_assoc native cap ordinary]
  exact (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add hNative hCap) hOrdinary) hBank).trans
    ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _))

theorem ActualDirectionalMoviePlan.atlas_inventory_bound_with_rawCap
    {P : Finset (Box 4)} {M : ℕ+} {movie : Fin 4}
    {U : ActualDirectionalMovieStartup P M movie} {R : ActualDirectionalPlanRequests} {K B0 : ℕ}
    (L : ActualDirectionalMoviePlan U R K B0) {native cap ordinary bank rawCap : ℕ}
    (hNative : native ≤ K) (hCap : cap ≤ (L.D.sizing R K).arrayCount K)
    (hOrdinary : ordinary ≤ ActualOutsideMovieScalars.eventSlots K * (2 * K))
    (hBank : bank ≤ 3 * (L.D.sizing R K).bankCount U.early K) (hRawCap : rawCap ≤ L.D.capPorts) :
    native + (cap + ordinary) + bank + rawCap ≤ L.stationCount := by
  rw [L.station_count, ← Nat.add_assoc native cap ordinary]
  exact (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add hNative hCap) hOrdinary) hBank) hRawCap).trans
    (Nat.le_add_right _ _)

end ContinuousRectangleTilings
