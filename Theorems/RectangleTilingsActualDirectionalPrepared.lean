import Theorems.RectangleTilingsActualDirectionalLatePlan
import Theorems.RectangleTilingsActualProtectedRunReadback

/-! Invoke the exact protected scheduler, reserve the actual fixed bank
and common endpoint grid, and run the positive centre solver once the two
outside inductions have returned their literal data. -/

set_option autoImplicit false
set_option maxHeartbeats 50000000
set_option maxRecDepth 22500
noncomputable section

namespace ContinuousRectangleTilings

open ProjectedArray StraightMovieBridge
open ScheduledMovieRealization (bankObstacleKeys)
open scoped Classical

namespace ActualDirectionalMoviePlan

variable {P : Finset (Box 4)} {M : ℕ+} {movie : Fin 4}
  {U : ActualDirectionalMovieStartup P M movie} {R : ActualDirectionalPlanRequests} {K B0 : ℕ}
  (L : ActualDirectionalMoviePlan U R K B0)

abbrev BankKey := ScheduledMovieBankKey (ActualOutsideMovieScalars.eventSlots K)
  ((L.D.sizing R K).portsPerCell U.early K) (L.D.sizing R K).capPorts

def RequiredRunReadback
    {ι : Type} [DecidableEq ι] {A : HalfOpenLatticeBox 4} {I : Finset ι}
    {B : ι → HalfOpenLatticeBox 4} {kind : ι → DirectionalHoleKind movie}
    {top length gap countBound maxWidth expansion oldSide oldCount : ℕ}
    {S : ScheduledDirectionalMovie P A I B movie M kind U.floor.bottom top length gap countBound
      maxWidth expansion oldSide oldCount}
    (W : ScheduledMovieRealization S) : Prop :=
  ∀ r : PhysicalRunIndex I kind,
    ∃ Q : ProtectedRunSource P A (B r.val) movie (physicalRunAxis r).val M U.floor.bottom top
      W.expansion W.minSide W.portBound L.runBuffer (S.band (S.assign r)) (runTowardCollector (S.band (S.assign r)) S.time.lo),
      W.packet r = Q.packet ∧
      (∀ p j, j ≠ (physicalRunAxis r).val →
        (Q.packet.port p).upper j - (Q.packet.port p).lower j ≤ (U.runSideBound : ℤ)) ∧
      (Pairwise fun p q => (Q.packet.port p).SeparatedBy (Q.packet.port q) (U.runPairGap : ℤ)) ∧
      (∀ p, (W.minSide : ℤ) ≤ (Q.packet.port p).upper (physicalRunAxis r).val -
        (Q.packet.port p).lower (physicalRunAxis r).val) ∧
      (∀ p j, j ≠ (physicalRunAxis r).val → j ≠ movie →
        (U.runPairGap : ℤ) ≤ (Q.packet.port p).lower j - A.lower j ∧
        (U.runPairGap : ℤ) ≤ A.upper j - (Q.packet.port p).upper j) ∧
      ∃ H : RunPortSupportGroups Q.packet.port movie (physicalRunAxis r).val L.runGuard,
        H.HasBoundedFootprints U.runGroupBound

abbrev ScheduledLength := U.machine.stageHeight + L.machine.clock.middle + U.machine.stageHeight

structure Prepared
    {ι : Type} [DecidableEq ι] {A : HalfOpenLatticeBox 4} {I : Finset ι}
    {B : ι → HalfOpenLatticeBox 4} {kind : ι → DirectionalHoleKind movie}
    {top : ℕ}
    {S : ScheduledDirectionalMovie P A I B movie M kind U.floor.bottom top L.ScheduledLength
      (L.machine.schedule.gap K) K (L.machine.schedule.maxWidth K B0) (L.machine.schedule.expansion B0) U.early.oldSide U.early.oldCount}
    (W : ScheduledMovieRealization S) (phase : Site 3) (clearance size : ℕ) where
  card_le : I.card ≤ K
  top_le : U.floor.top ≤ top
  top_lt : top < U.floor.top + (M : ℕ)
  padding : S.padding = U.early.padding
  recoding : S.recodingHeight = L.machine.schedule.collar K
  expansion : W.expansion = L.machine.schedule.expansion B0
  runSide : W.minSide = U.early.runSide
  runCount : W.portBound = U.early.runCount
  geom : ∀ p ∈ I, DirectionalHoleAdmissible A (B p) movie M U.early.minimum B0 clearance (kind p)
  separated : (I : Set ι).Pairwise fun p q => (B p).SeparatedBy (B q) (clearance : ℤ)
  charge : finiteRegionCharge P (A.finsetCells \ W.rawPhysical) = 0
  clear : L.machine.schedule.clearanceFloor ≤ clearance
  size_le : L.machine.schedule.sizeFloor ≤ size
  ambient : ∀ j, (size : ℤ) ≤ A.upper j - A.lower j
  chronology : ∀ c ∈ S.clusters, ∀ count : ℕ, 0 < count → count ≤ L.machine.schedule.localCount K →
    let V := S.recodingInterval c
    ∃ C : LiteralMovieChronology V.lower V.upper M, C.count = count ∧
      (∀ k < C.count, U.early.slot ≤ (C.cell k).width) ∧
      (∀ k, k + 1 < C.count → (C.cell k).width = U.early.slot)
  protectedRun : L.RequiredRunReadback W
  runClips : ActualRunClipReadback W
  grid : SharedMovieEndpointGrid M (ActualOutsideMovieScalars.eventSlots K) (projectedLatticeBox A movie)
    I (fun p => projectedLatticeBox (W.physicalBox p) movie) L.machine.side L.machine.width L.machine.depth
    (L.rooms.roomMarginNeed L.machine.arrayGap) L.machine.spatial.outerMargin L.machine.spatial.reserveGap
  macroBank : PreselectedTransverseLanes L.bankMesh phase (projectedLatticeBox A movie) (Finset.univ : Finset Unit)
    (bankObstacleKeys I) (W.bankObstacle grid.machine)
    (((L.D.sizing R K).bankCount U.early K + 1) * (L.machine.spatial.bankSide + (L.bankMesh : ℕ) * L.machine.spatial.bankGap))
    L.machine.spatial.bankGap L.machine.spatial.bankMargin
  bank : PreselectedTransverseLanes L.bankMesh phase (projectedLatticeBox A movie) (Finset.univ : Finset L.BankKey)
    (bankObstacleKeys I) (W.bankObstacle grid.machine)
    L.machine.spatial.bankSide L.machine.spatial.bankGap L.machine.spatial.bankMargin
  bank_nested : ∀ p, (bank.box p).IsNestedIn (macroBank.box ((), p.2))
  machineWidth : ∀ j,
    (L.rooms.machineNeed M U.machine L.machine.collars U.scale L.machine.arrayGap L.machine.arrayRoom
      L.machine.trackCount : ℤ) ≤ grid.machine.upper j - grid.machine.lower j ∧
    grid.machine.upper j - grid.machine.lower j ≤ ((((M : ℕ) + 1) * L.machine.width + L.machine.depth : ℕ) : ℤ)
  time : MachineRecodingTiming M S.time.lo U.machine.stageHeight L.machine.clock.middle
    L.machine.clock.collar L.machine.clock.center
  center : LiteralMovieChronology time.left.upper time.right.lower M
  center_count : center.count = 3 * (M : ℕ)
  center_height : center.height = L.machine.clock.center
  center_left : S.time.lo ≤ time.left.upper
  center_left_phase : S.time.lo ≡ time.left.upper [ZMOD (M : ℤ)]
  center_right : -S.outsideStart ≤ -time.right.lower
  center_right_phase : -S.outsideStart ≡ -time.right.lower [ZMOD (M : ℤ)]
  center_width : ∀ k < center.count,
    max L.machine.budget.numerics.movieMinimum (U.machine.terminalWidth + (M : ℕ)) ≤ (center.cell k).width
  bootstrap : PositiveArrayStage (projectedLatticeBox A movie).finsetCells
    (ArrayBoundary.empty P movie U.scale) (ArrayBoundary.empty P movie U.scale)
    (W.wrappedPhysical ∩ extrudedRegion movie (A.lower movie) (U.floor.bottom + S.initialOutsideWidth)
      (projectedLatticeBox A movie).finsetCells) (A.lower movie) (U.floor.bottom + S.initialOutsideWidth)
  nativeCap : ScheduledMovieRealization.UpperCapCollars W U.cap.capPad L.D.capCoarse L.capWidth U.cap.radius (L.cap.space : ℤ)
  lookahead : ∀ V : UpperCapRecodingWindow S,
    Nonempty (ScheduledMovieRealization.UpperCapLookahead nativeCap V (fun p => projectedLatticeBox (B p) movie)
      L.lookWidth (max (B0 + 2 * L.lookWidth + (M : ℕ)) (W.expansion + L.lookWidth + 4 * L.D.capCoarse)))

def Prepared.localBank
    {ι : Type} [DecidableEq ι] {A : HalfOpenLatticeBox 4} {I : Finset ι}
    {B : ι → HalfOpenLatticeBox 4} {kind : ι → DirectionalHoleKind movie} {top : ℕ}
    {S : ScheduledDirectionalMovie P A I B movie M kind U.floor.bottom top L.ScheduledLength
      (L.machine.schedule.gap K) K (L.machine.schedule.maxWidth K B0) (L.machine.schedule.expansion B0) U.early.oldSide U.early.oldCount}
    {W : ScheduledMovieRealization S} {phase : Site 3} {clearance size : ℕ}
    (V : L.Prepared W phase clearance size) :=
  V.bank.withGap L.rooms.laneGap L.bank_local_gap

def ExecutesOutside (phase : Site 3) : Prop :=
  ∀ {ι : Type} [DecidableEq ι] {A : HalfOpenLatticeBox 4} {I : Finset ι}
    {B : ι → HalfOpenLatticeBox 4} {kind : ι → DirectionalHoleKind movie} {top : ℕ}
    {S : ScheduledDirectionalMovie P A I B movie M kind U.floor.bottom top L.ScheduledLength
      (L.machine.schedule.gap K) K (L.machine.schedule.maxWidth K B0) (L.machine.schedule.expansion B0) U.early.oldSide U.early.oldCount}
    (W : ScheduledMovieRealization S) (clearance size : ℕ) (V : L.Prepared W phase clearance size),
    ∃ (α β : Type) (JL : Finset α) (JR : Finset β),
      Nonempty (ActualOutsideMachineData W V.grid V.bank V.time V.center U.scale L.machine.arrayGap
        ((L.D.sizing R K).arrayCount K) ((L.D.sizing R K).bankCount U.early K)
        U.cutoff U.machine.terminalWidth U.machine.phasePad U.machine.rawBound L.machine.budget.numerics.sourceGuard
        U.machine.rodMinimum U.machine.clearance U.machine.exteriorMinimum JL JR)

theorem compile_with_outside (hP : TwoAxisCondition P)
    (hM : ∀ Q ∈ P, ∀ j, (Q j : ℕ) ∣ (M : ℕ))
    (phase : Site 3) (hOutside : L.ExecutesOutside phase) :
    ∃ G size : ℕ, U.early.minimum ≤ G ∧ 0 < size ∧ DirectionalFillerAt P M movie U.early.minimum K B0 G size := by
  obtain ⟨bootClear, bootSize, _, _, boot⟩ := U.bottom_bootstrap K B0 L.runExpansion
  let B : RealizedMovieSizing U.early :=
    { L.machine.schedule with
      clearanceFloor := max L.machine.schedule.clearanceFloor bootClear
      sizeFloor := max L.machine.schedule.sizeFloor bootSize }
  apply L.bootstrap_compile
  refine ⟨B, ?_, ?_⟩
  · change L.baseMinimum ≤ L.machine.schedule.basePadding
    rw [L.machine.schedulePadding]
    exact (le_max_left _ _).trans (le_max_right _ _)
  intro clearance size hMin hClear _ hSize ι inst A I hole kind hCard hAmbient hGeom hSep top hTopLo hTopHi
  have hLength : B.length = L.ScheduledLength := L.machine.scheduleClock
  rw [hLength]
  intro S hPad hRec hChron W hExpansion hSide hCount hProtected hZero
  have hMainClear : L.machine.schedule.clearanceFloor ≤ clearance := (le_max_left _ _).trans hClear
  have hMainSize : L.machine.schedule.sizeFloor ≤ size := (le_max_left _ _).trans hSize
  have hProjected (j : Fin 3) : (size : ℤ) ≤
      (projectedLatticeBox A movie).upper j - (projectedLatticeBox A movie).lower j := hAmbient (movie.succAbove j)
  have hExp : W.expansion = L.runExpansion := hExpansion.trans L.expansion_eq
  obtain ⟨grid, macroBank, bank, hNested, hWidths⟩ :=
    L.machine.buildGridAndBank (τ := L.BankKey) W phase U.early.minimum B0 clearance
      (le_of_eq ((L.D.sizing R K).bankCount_exact U.early K)) hCard
      (by rw [hExpansion]; exact le_rfl) hGeom
      (fun j => (Int.ofNat_le.mpr (L.machine.ambientBank.trans (L.machine.scheduleAmbient.trans hMainSize))).trans
        (hProjected j))
  obtain ⟨time, center, hc, hh, hL, hLP, hR, hRP, hWidth⟩ :=
    L.machine.clock.clock S.time.lo
  have hR' : -S.outsideStart ≤ -time.right.lower := hR
  have hRP' : -S.outsideStart ≡ -time.right.lower [ZMOD (M : ℤ)] := hRP
  have hBoot := boot W U.scale hExp hCard
    (fun j => (Int.ofNat_le.mpr ((le_max_right _ _).trans hSize)).trans (hAmbient j))
    (fun p hp => (hGeom p hp).weaken U.bottom_minimum le_rfl ((le_max_right _ _).trans hClear))
    (fun _ hp _ hq hn => (hSep hp hq hn).lower_gap (Int.ofNat_le.mpr ((le_max_right _ _).trans hClear))) hZero
  obtain ⟨native⟩ := L.capNative W ((U.cap.topFloor_bounds.2.1.trans U.cap_top).trans hTopLo)
    (hTopHi.trans_le U.early.top_le) hExp
    (fun j => (Int.ofNat_le.mpr (L.native_ambient.trans hMainSize)).trans (hAmbient j))
    (fun p hp => (hGeom p hp).weaken le_rfl le_rfl (L.native_clearance.trans hMainClear))
    (fun _ hp _ hq hn => (hSep hp hq hn).lower_gap (Int.ofNat_le.mpr (L.native_clearance.trans hMainClear))) hZero
  have hProtected' : L.RequiredRunReadback W := hProtected
  choose packets hPackets hWidths' _ _ _ _ using hProtected'
  let runs := S.protectedRunClipReadback W (fun c => runTowardCollector (S.band c) S.time.lo)
    packets hPackets (hSide.symm ▸ U.early.runSide_pos) U.runSideBound hWidths'
  let V : L.Prepared W phase clearance size := {
    card_le := hCard
    top_le := hTopLo
    top_lt := hTopHi
    padding := hPad
    recoding := hRec
    expansion := hExpansion
    runSide := hSide
    runCount := hCount
    geom := hGeom
    separated := hSep
    charge := hZero
    clear := hMainClear
    size_le := hMainSize
    ambient := hAmbient
    chronology := hChron
    protectedRun := hProtected
    runClips := runs
    grid := grid
    macroBank := macroBank
    bank := bank
    bank_nested := hNested
    machineWidth := hWidths
    time := time
    center := center
    center_count := hc
    center_height := hh
    center_left := hL
    center_left_phase := hLP
    center_right := hR'
    center_right_phase := hRP'
    center_width := hWidth
    bootstrap := hBoot
    nativeCap := native
    lookahead := fun window =>
      L.lookahead W native window hExp hRec U.bottom_pos (U.cap_top_pos.trans_le (U.cap_top.trans hTopLo))
        U.early.minimum_pos (U.look_top.trans hTopLo) hTopHi.le
        (fun j => (Int.ofNat_le.mpr (L.look_ambient.trans hMainSize)).trans (hAmbient j))
        (fun p hp => (hGeom p hp).weaken le_rfl le_rfl (L.look_clearance.trans hMainClear))
        (fun _ hp _ hq hn => (hSep hp hq hn).lower_gap (Int.ofNat_le.mpr (L.look_clearance.trans hMainClear))) }
  obtain ⟨α, β, JL, JR, ⟨outside⟩⟩ := hOutside W clearance size V
  exact L.machine.finish_from_actualOutside W V.grid V.bank V.time V.center JL JR outside V.runClips
    hP hM U.bottom_period U.stage_period U.stage_pos hCard hExpansion.le
    (fun j => (Int.ofNat_le.mpr (L.machine.scheduleAmbient.trans hMainSize)).trans (hProjected j))
    hMainClear hGeom hSep hZero (max_le U.min_machine (max_le U.min_exterior (L.machine_spine.trans U.min_spine)))
    (max_le U.scale_machine (L.machine_spine.trans U.scale_spine))
    (max_le (U.terminal_cutoff.trans U.terminal_aperture) U.terminal_aperture)
    U.raw_face U.raw_terminal U.aperture_rods U.machine_guard U.aperture_transverse U.machine_needs
    (U.exterior_terminal.trans (le_max_right _ _))
    ((U.exterior_pad.trans (Nat.le_add_right _ _)).trans (le_max_right _ _))
    (U.exterior_le_sourceGuard L.machine.budget) hc hWidth

end ActualDirectionalMoviePlan

theorem ActualDirectionalMovieStartup.uniformFiller_of_actualOutside
    {P : Finset (Box 4)} {M : ℕ+} {movie : Fin 4}
    (U : ActualDirectionalMovieStartup P M movie) (hP : TwoAxisCondition P)
    (hM : ∀ Q ∈ P, ∀ j, (Q j : ℕ) ∣ (M : ℕ)) (phase : Site 3)
    (requests : ℕ → ℕ → ActualDirectionalPlanRequests)
    (outside : ∀ K B0, U.early.minimum ≤ B0 →
      ∀ plan : ActualDirectionalMoviePlan U (requests K B0) K B0, plan.ExecutesOutside phase) :
    HasUniformDirectionalFiller P M movie := by
  refine ⟨U.early.minimum, U.early.minimum_pos, ?_⟩
  intro K B0 hBound
  obtain ⟨plan⟩ := U.choose_actualPlan (requests K B0) K B0
  exact plan.compile_with_outside hP hM phase (outside K B0 hBound plan)

end ContinuousRectangleTilings