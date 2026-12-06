import Theorems.RectangleTilingsActualMachineRoomBankScalars

/-! Collect the actual post-count machine choices in scheduler order.
The ambient box and literal outside sources are supplied only after all
compile, parking and clock thresholds have been fixed. -/

set_option autoImplicit false
set_option maxHeartbeats 20000000
noncomputable section

namespace ContinuousRectangleTilings

open ProjectedArray
open scoped Classical

def ActualMovieBankCompilerAt
    (M mesh : ℕ+) (events K bankCount physicalBound side width depth machineFloor
      roomMargin outerMargin reserveGap bankSide bankGap bankMargin ambientNeed : ℕ) : Prop :=
  ∀ {ι τ : Type} [DecidableEq ι] [Fintype τ] {P : Finset (Box 4)} {A : HalfOpenLatticeBox 4}
    {I : Finset ι} {B : ι → HalfOpenLatticeBox 4} {movie : Fin 4}
    {kind : ι → DirectionalHoleKind movie}
    {bottom top length gap countBound maxWidth oldExpansion oldA oldK : ℕ}
    {S : ScheduledDirectionalMovie P A I B movie M kind bottom top length gap countBound maxWidth oldExpansion oldA oldK}
    (W : ScheduledMovieRealization S) (phase : Site 3) (g0 B0 G₀ : ℕ),
  Fintype.card τ ≤ bankCount → I.card ≤ K → max B0 W.expansion ≤ physicalBound →
  (∀ p ∈ I, DirectionalHoleAdmissible A (B p) movie M g0 B0 G₀ (kind p)) →
  (∀ j, (ambientNeed : ℤ) ≤ (projectedLatticeBox A movie).upper j - (projectedLatticeBox A movie).lower j) →
  let base := projectedLatticeBox A movie
  let physical (p : ι) := projectedLatticeBox (W.physicalBox p) movie
  let bankRoom := (bankCount + 1) * (bankSide + (mesh : ℕ) * bankGap)
  let machineBound := ((M : ℕ) + 1) * width + depth
  ∃ G : SharedMovieEndpointGrid M events base I physical side width depth roomMargin outerMargin reserveGap,
  ∃ outerBank : PreselectedTransverseLanes mesh phase base (Finset.univ : Finset Unit)
    (ScheduledMovieRealization.bankObstacleKeys I) (W.bankObstacle G.machine) bankRoom bankGap bankMargin,
  ∃ fineBank : PreselectedTransverseLanes mesh phase base (Finset.univ : Finset τ)
    (ScheduledMovieRealization.bankObstacleKeys I) (W.bankObstacle G.machine) bankSide bankGap bankMargin,
    (∀ p, (fineBank.box p).IsNestedIn (outerBank.box ((), p.2))) ∧
    ∀ j, (machineFloor : ℤ) ≤ G.machine.upper j - G.machine.lower j ∧
      G.machine.upper j - G.machine.lower j ≤ (machineBound : ℤ)

structure ActualMovieMachinePlan (P : Finset (Box 4)) (M mesh : ℕ+) (movie : Fin 4)
    {floor : MovieEarlyFloors} (early : MovieEarlySizes M floor)
    (E : ActualMachineEarlyScalars) (F : ActualOutsideMovieScalars) (rooms : ActualOutsideRoomFloors)
    (K B0 scale cutoff capMinimum a baseMinimum requestedSpace additionalGap : ℕ) (kb oldFat oldClear : Fin 3 → ℕ) where
  trackCount : ℕ
  exportBound : ℕ
  budget : ParkedCollectorCenterBudget P M movie cutoff E.terminalWidth capMinimum a E.rawBound E.phasePad
    (max B0 (scale * (M : ℕ))) E.rawBound (K + trackCount) (F.collectorSourceCount early K exportBound) kb oldFat oldClear
  clock : ActualMachineTiming M E exportBound budget.numerics.movieMinimum
  collars : ActualMachineCollarScalars
  collarGuardPos : 0 < collars.guard
  collarWidthPos : 0 < collars.width
  collarHeightPos : 0 < collars.height
  collarSourceGap : collars.sourceGap =
    max (collars.guard + (E.rodMinimum + 2 * (E.fine : ℕ) : ℕ)) (E.separation : ℤ)
  trackSpace : ℕ
  sourceSpace : requestedSpace ≤ trackSpace
  centerSpace : budget.numerics.sourceGuard ≤ trackSpace
  collarSpace : collars.sourceGap ≤ (trackSpace : ℤ)
  zeroPortGap : collars.roomGap ≤ trackSpace
  arrayGap : ℕ
  arrayRoom : ℕ
  buildMachine : OwnedMachineCompilerAt P M movie E.aperture E.stageHeight scale (F.arrayCount K) trackCount exportBound
    trackSpace arrayGap arrayRoom (E.originalGuard : ℤ)
  solveCollars : RegisteredMachineCollarCompilerAt P M movie E.minimumPort E.minimumPhysical E.rodMinimum
    E.rawBound E.terminalWidth E.phasePad E.clearance E.separation E.collarNeeds E.fine
    scale (max B0 (scale * (M : ℕ))) (K + trackCount) (F.collectorSourceCount early K exportBound)
    trackCount collars.roomGap collars.roomFloor collars.guard collars.width collars.height collars.sourceGap
  exteriorFat : ℕ
  exteriorClearance : ℕ
  exteriorFatPos : 0 < exteriorFat
  exteriorClearancePos : 0 < exteriorClearance
  solveExterior : BankedMachineExteriorCompilerAt P M movie E.exteriorMinimum (F.bankCount early K) K B0
    exteriorFat exteriorClearance
  side : ℕ
  width : ℕ
  depth : ℕ
  sidePos : 0 < side
  widthPos : 0 < width
  depthPos : 0 < depth
  sidePeriod : (M : ℕ) ∣ side
  widthPeriod : (M : ℕ) ∣ width
  depthPeriod : (M : ℕ) ∣ depth
  sideLarge : rooms.endpointNeed M scale arrayGap ≤ side
  widthLarge : rooms.machineNeed M E collars scale arrayGap arrayRoom trackCount ≤ width
  depthLarge : rooms.machineNeed M E collars scale arrayGap arrayRoom trackCount ≤ depth
  spatial : ActualMachineGridBankScalars
  spatial_eq : spatial = ActualMachineGridBankScalars.choose M mesh E collars rooms B0 width depth
    exteriorFat exteriorClearance budget.numerics.sourceGuard budget.numerics.ambientMinimum
  faceRoom : ℕ
  faceRoomPos : 0 < faceRoom
  bankRoom : ℕ
  bankRoomPos : 0 < bankRoom
  ambient : ℕ
  ambient_pos : 0 < ambient
  ambientBank : bankRoom ≤ ambient
  ambientFace : faceRoom ≤ ambient
  ambientGeometry : spatial.ambient ≤ ambient
  schedule : RealizedMovieSizing early
  scheduleWork : schedule.work = F.work
  scheduleClock : schedule.length = E.fullMovieLength clock.middle
  schedulePadding : schedule.basePadding = max early.padding (max baseMinimum F.basePadding)
  scheduleGap : additionalGap ≤ schedule.gap K
  scheduleSources : F.portsPerCell early K = schedule.localCount K
  scheduleClearance : spatial.clearance ≤ schedule.clearanceFloor
  scheduleAmbient : ambient ≤ schedule.sizeFloor
  buildGridAndBank : ActualMovieBankCompilerAt M mesh (ActualOutsideMovieScalars.eventSlots K) K (F.bankCount early K)
    (max B0 (schedule.expansion B0)) side width depth (rooms.machineNeed M E collars scale arrayGap arrayRoom trackCount)
    (rooms.roomMarginNeed arrayGap) spatial.outerMargin spatial.reserveGap spatial.bankSide spatial.bankGap spatial.bankMargin bankRoom
  buildFaces : MachineCollectorFaceCompilerAt P M movie E.terminalWidth E.slotNeed E.transverse E.slot E.aperture
    exportBound (K + 1 + F.bankCount early K) E.rawBound
    (max (max B0 (schedule.expansion B0)) (max (((M : ℕ) + 1) * width + depth) E.rawBound))
    spatial.bankGap spatial.bankMargin faceRoom

theorem ActualMovieMachinePlan.choose_with_selectedStages
    {P : Finset (Box 4)} {M : ℕ+} {movie : Fin 4} (mesh : ℕ+)
    {floor : MovieEarlyFloors} (early : MovieEarlySizes M floor)
    (E : ActualMachineEarlyScalars) (F : ActualOutsideMovieScalars) (rooms : ActualOutsideRoomFloors)
    (K B0 scale cutoff capMinimum a baseMinimum requestedSpace additionalGap : ℕ) (kb oldFat oldClear : Fin 3 → ℕ)
    (hH : 0 < E.stageHeight) (hHPeriod : (M : ℕ) ∣ E.stageHeight)
    (trackCount exportBound : ℕ)
    (hFaces : ∀ exportBound obstacleCount sourceBound obstacleBound gap margin, ∃ roomWidth : ℕ, 0 < roomWidth ∧
      MachineCollectorFaceCompilerAt P M movie E.terminalWidth E.slotNeed E.transverse E.slot E.aperture
        exportBound obstacleCount sourceBound obstacleBound gap margin roomWidth)
    (hExterior : ∀ laneCount oldCount oldBound, ∃ fat clearance : ℕ, 0 < fat ∧ 0 < clearance ∧
      BankedMachineExteriorCompilerAt P M movie E.exteriorMinimum laneCount oldCount oldBound fat clearance)
    (centerBudget : ParkedCollectorCenterBudget P M movie cutoff E.terminalWidth capMinimum a E.rawBound E.phasePad
      (max B0 (scale * (M : ℕ))) E.rawBound (K + trackCount) (F.collectorSourceCount early K exportBound) kb oldFat oldClear)
    (collars : ActualMachineCollarScalars) (hCG : 0 < collars.guard)
    (hCW : 0 < collars.width) (hCH : 0 < collars.height)
    (hCS : collars.sourceGap = max (collars.guard + (E.rodMinimum + 2 * (E.fine : ℕ) : ℕ)) (E.separation : ℤ))
    (solveCollars : RegisteredMachineCollarCompilerAt P M movie E.minimumPort E.minimumPhysical E.rodMinimum
      E.rawBound E.terminalWidth E.phasePad E.clearance E.separation E.collarNeeds E.fine
      scale (max B0 (scale * (M : ℕ))) (K + trackCount) (F.collectorSourceCount early K exportBound)
      trackCount collars.roomGap collars.roomFloor collars.guard collars.width collars.height collars.sourceGap)
    (trackSpace arrayGap arrayRoom : ℕ)
    (hRequested : requestedSpace ≤ trackSpace) (hCenterSpace : centerBudget.numerics.sourceGuard ≤ trackSpace)
    (hCollarGap : collars.sourceGap ≤ (trackSpace : ℤ)) (hZeroGap : collars.roomGap ≤ trackSpace)
    (buildMachine : OwnedMachineCompilerAt P M movie E.aperture E.stageHeight scale
      (F.arrayCount K) trackCount exportBound trackSpace arrayGap arrayRoom (E.originalGuard : ℤ)) :
    ∃ plan : ActualMovieMachinePlan P M mesh movie early E F rooms
      K B0 scale cutoff capMinimum a baseMinimum requestedSpace additionalGap kb oldFat oldClear,
      plan.trackCount = trackCount ∧ plan.exportBound = exportBound ∧ plan.arrayGap = arrayGap ∧
      HEq plan.budget centerBudget ∧
      plan.budget.numerics.sourceGuard = centerBudget.numerics.sourceGuard ∧
      plan.budget.spineMinimum = centerBudget.spineMinimum := by
  obtain ⟨clock⟩ := ActualMachineTiming.choose E centerBudget hHPeriod exportBound
  obtain ⟨fat, clearance, hFat, hClearance, solveExterior⟩ := hExterior (F.bankCount early K) K B0
  let base := max early.padding (max baseMinimum F.basePadding)
  let wrappedWidth := B0 + 2 * base + (M : ℕ)
  let physicalRoomBound := max B0 wrappedWidth
  obtain ⟨side, width, depth, hSide, hWidth, hDepth, hsM, hwM, hdM, hs, hw, hd, grid⟩ :=
    exists_actualMachineRoomBank_dimensionsFirst M E collars rooms scale arrayGap arrayRoom trackCount
      K (F.bankCount early K) physicalRoomBound
  let s := ActualMachineGridBankScalars.choose M mesh E collars rooms B0 width depth fat clearance
    centerBudget.numerics.sourceGuard centerBudget.numerics.ambientMinimum
  obtain ⟨bankRoom, hBankRoom, hRoomGeometry, buildGrid⟩ :=
    grid mesh B0 fat clearance centerBudget.numerics.sourceGuard centerBudget.numerics.ambientMinimum
  let obstacleBound := max physicalRoomBound (max (((M : ℕ) + 1) * width + depth) E.rawBound)
  obtain ⟨faceRoom, hFaceRoom, buildFaces⟩ := hFaces exportBound (K + 1 + F.bankCount early K)
    E.rawBound obstacleBound s.bankGap s.bankMargin
  let ambient := max bankRoom faceRoom
  let schedule := clock.realizedMovieSizing E hH hHPeriod F baseMinimum additionalGap s.clearance ambient early
  have hAmbient : 0 < ambient := hBankRoom.trans_le (le_max_left _ _)
  have hSchedule := clock.realizedMovieSizing_bounds E hH hHPeriod F baseMinimum additionalGap s.clearance ambient early K
  exact ⟨{
    trackCount := trackCount
    exportBound := exportBound
    budget := centerBudget
    clock := clock
    collars := collars
    collarGuardPos := hCG
    collarWidthPos := hCW
    collarHeightPos := hCH
    collarSourceGap := hCS
    trackSpace := trackSpace
    sourceSpace := hRequested
    centerSpace := hCenterSpace
    collarSpace := hCollarGap
    zeroPortGap := hZeroGap
    arrayGap := arrayGap
    arrayRoom := arrayRoom
    buildMachine := buildMachine
    solveCollars := solveCollars
    exteriorFat := fat
    exteriorClearance := clearance
    exteriorFatPos := hFat
    exteriorClearancePos := hClearance
    solveExterior := solveExterior
    side := side
    width := width
    depth := depth
    sidePos := hSide
    widthPos := hWidth
    depthPos := hDepth
    sidePeriod := hsM
    widthPeriod := hwM
    depthPeriod := hdM
    sideLarge := hs
    widthLarge := hw
    depthLarge := hd
    spatial := s
    spatial_eq := rfl
    faceRoom := faceRoom
    faceRoomPos := hFaceRoom
    bankRoom := bankRoom
    bankRoomPos := hBankRoom
    ambient := ambient
    ambient_pos := hAmbient
    ambientBank := le_max_left _ _
    ambientFace := le_max_right _ _
    ambientGeometry := hRoomGeometry.trans (le_max_left _ _)
    schedule := schedule
    scheduleWork := rfl
    scheduleClock := hSchedule.2.1
    schedulePadding := rfl
    scheduleGap := hSchedule.2.2.2.1
    scheduleSources := hSchedule.2.2.1
    scheduleClearance := hSchedule.2.2.2.2.1
    scheduleAmbient := hSchedule.2.2.2.2.2
    buildGridAndBank := buildGrid
    buildFaces := buildFaces }, rfl, rfl, rfl, HEq.rfl, rfl, rfl⟩

theorem ActualMovieMachinePlan.choose_with_center
    {P : Finset (Box 4)} {M : ℕ+} {movie : Fin 4} (mesh : ℕ+)
    {floor : MovieEarlyFloors} (early : MovieEarlySizes M floor)
    (E : ActualMachineEarlyScalars) (F : ActualOutsideMovieScalars) (rooms : ActualOutsideRoomFloors)
    (K B0 scale cutoff capMinimum a baseMinimum requestedSpace additionalGap : ℕ) (kb oldFat oldClear : Fin 3 → ℕ)
    (hH : 0 < E.stageHeight) (hHPeriod : (M : ℕ) ∣ E.stageHeight)
    (trackCount exportBound : ℕ)
    (hOwned : ∀ trackSpace, ∃ arrayGap roomFloor : ℕ,
      OwnedMachineCompilerAt P M movie E.aperture E.stageHeight scale (F.arrayCount K) trackCount exportBound
        trackSpace arrayGap roomFloor (E.originalGuard : ℤ))
    (hFaces : ∀ exportBound obstacleCount sourceBound obstacleBound gap margin, ∃ roomWidth : ℕ, 0 < roomWidth ∧
      MachineCollectorFaceCompilerAt P M movie E.terminalWidth E.slotNeed E.transverse E.slot E.aperture
        exportBound obstacleCount sourceBound obstacleBound gap margin roomWidth)
    (hCollars : ∀ physicalBound nativeCount sourceCount trackCount,
      ∃ L : ActualMachineCollarScalars, 0 < L.guard ∧ 0 < L.width ∧ 0 < L.height ∧
        L.sourceGap = max (L.guard + (E.rodMinimum + 2 * (E.fine : ℕ) : ℕ)) (E.separation : ℤ) ∧
        RegisteredMachineCollarCompilerAt P M movie E.minimumPort E.minimumPhysical E.rodMinimum
          E.rawBound E.terminalWidth E.phasePad E.clearance E.separation E.collarNeeds E.fine
          scale physicalBound nativeCount sourceCount trackCount L.roomGap L.roomFloor L.guard L.width L.height L.sourceGap)
    (hExterior : ∀ laneCount oldCount oldBound, ∃ fat clearance : ℕ, 0 < fat ∧ 0 < clearance ∧
      BankedMachineExteriorCompilerAt P M movie E.exteriorMinimum laneCount oldCount oldBound fat clearance)
    (centerBudget : ParkedCollectorCenterBudget P M movie cutoff E.terminalWidth capMinimum a E.rawBound E.phasePad
      (max B0 (scale * (M : ℕ))) E.rawBound (K + trackCount) (F.collectorSourceCount early K exportBound) kb oldFat oldClear) :
    ∃ plan : ActualMovieMachinePlan P M mesh movie early E F rooms
      K B0 scale cutoff capMinimum a baseMinimum requestedSpace additionalGap kb oldFat oldClear,
      plan.trackCount = trackCount ∧ plan.exportBound = exportBound ∧ HEq plan.budget centerBudget := by
  let physicalBound := max B0 (scale * (M : ℕ))
  let nativeCount := K + trackCount
  let sourceCount := F.collectorSourceCount early K exportBound
  obtain ⟨collars, hCG, hCW, hCH, hCS, solveCollars⟩ := hCollars physicalBound nativeCount sourceCount trackCount
  let trackSpace := max requestedSpace (max centerBudget.numerics.sourceGuard (max collars.sourceGap.toNat collars.roomGap))
  have hZeroGap : collars.roomGap ≤ trackSpace :=
    (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hCollarGap : collars.sourceGap ≤ (trackSpace : ℤ) := by
    have h : collars.sourceGap.toNat ≤ trackSpace :=
      (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
    exact by omega
  obtain ⟨arrayGap, arrayRoom, buildMachine⟩ := hOwned trackSpace
  obtain ⟨plan, hTracks, hExports, _, hBudget, _, _⟩ :=
    ActualMovieMachinePlan.choose_with_selectedStages mesh early E F rooms K B0 scale cutoff capMinimum a
      baseMinimum requestedSpace additionalGap kb oldFat oldClear hH hHPeriod trackCount exportBound
      hFaces hExterior centerBudget collars hCG hCW hCH hCS solveCollars trackSpace arrayGap arrayRoom
      (le_max_left _ _) ((le_max_left _ _).trans (le_max_right _ _)) hCollarGap hZeroGap buildMachine
  exact ⟨plan, hTracks, hExports, hBudget⟩

theorem ActualMovieMachinePlan.choose_counted
    {P : Finset (Box 4)} {M : ℕ+} {movie : Fin 4} (mesh : ℕ+)
    {floor : MovieEarlyFloors} (early : MovieEarlySizes M floor)
    (E : ActualMachineEarlyScalars) (F : ActualOutsideMovieScalars) (rooms : ActualOutsideRoomFloors)
    (K B0 scale cutoff capMinimum a baseMinimum requestedSpace additionalGap : ℕ) (kb oldFat oldClear : Fin 3 → ℕ)
    (hH : 0 < E.stageHeight) (hHPeriod : (M : ℕ) ∣ E.stageHeight)
    (trackCount exportBound : ℕ)
    (hOwned : ∀ trackSpace, ∃ arrayGap roomFloor : ℕ,
      OwnedMachineCompilerAt P M movie E.aperture E.stageHeight scale (F.arrayCount K) trackCount exportBound
        trackSpace arrayGap roomFloor (E.originalGuard : ℤ))
    (hFaces : ∀ exportBound obstacleCount sourceBound obstacleBound gap margin, ∃ roomWidth : ℕ, 0 < roomWidth ∧
      MachineCollectorFaceCompilerAt P M movie E.terminalWidth E.slotNeed E.transverse E.slot E.aperture
        exportBound obstacleCount sourceBound obstacleBound gap margin roomWidth)
    (hCollars : ∀ physicalBound nativeCount sourceCount trackCount,
      ∃ L : ActualMachineCollarScalars, 0 < L.guard ∧ 0 < L.width ∧ 0 < L.height ∧
        L.sourceGap = max (L.guard + (E.rodMinimum + 2 * (E.fine : ℕ) : ℕ)) (E.separation : ℤ) ∧
        RegisteredMachineCollarCompilerAt P M movie E.minimumPort E.minimumPhysical E.rodMinimum
          E.rawBound E.terminalWidth E.phasePad E.clearance E.separation E.collarNeeds E.fine
          scale physicalBound nativeCount sourceCount trackCount L.roomGap L.roomFloor L.guard L.width L.height L.sourceGap)
    (hExterior : ∀ laneCount oldCount oldBound, ∃ fat clearance : ℕ, 0 < fat ∧ 0 < clearance ∧
      BankedMachineExteriorCompilerAt P M movie E.exteriorMinimum laneCount oldCount oldBound fat clearance)
    (hCenter : ∀ physicalBound physicalCount sourceCount,
      Nonempty (ParkedCollectorCenterBudget P M movie cutoff E.terminalWidth capMinimum a E.rawBound E.phasePad
        physicalBound E.rawBound physicalCount sourceCount kb oldFat oldClear)) :
    ∃ plan : ActualMovieMachinePlan P M mesh movie early E F rooms
      K B0 scale cutoff capMinimum a baseMinimum requestedSpace additionalGap kb oldFat oldClear,
      plan.trackCount = trackCount ∧ plan.exportBound = exportBound := by
  obtain ⟨budget⟩ :=
    hCenter (max B0 (scale * (M : ℕ))) (K + trackCount) (F.collectorSourceCount early K exportBound)
  obtain ⟨plan, ht, he, _⟩ := ActualMovieMachinePlan.choose_with_center mesh early E F rooms K B0 scale cutoff
    capMinimum a baseMinimum requestedSpace additionalGap kb oldFat oldClear hH hHPeriod trackCount exportBound
    hOwned hFaces hCollars hExterior budget
  exact ⟨plan, ht, he⟩

end ContinuousRectangleTilings
