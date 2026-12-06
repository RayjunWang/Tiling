import Theorems.RectangleTilingsActualDirectionalPrepared
import Theorems.RectangleTilingsActualCapRoomEmission
import Theorems.RectangleTilingsActualStandaloneStableParking
import Theorems.RectangleTilingsActualCapArrayState
import Theorems.RectangleTilingsActualCapOutsideGeometry
import Theorems.RectangleTilingsActualStandaloneCapHandoff
import Theorems.RectangleTilingsActualBankStockAtlas
import Theorems.RectangleTilingsOrdinaryPriorBankStock
import Theorems.RectangleTilingsSharedMovieEndpointAdditionalObstacles
import Theorems.RectangleTilingsActualOutsideStock
import Theorems.RectangleTilingsCausalOutsideFamilyCollectorSlots

/-! The actual cap and its standalone parking start from the same protected
schedule, endpoint grid and bank used by the ordinary and central stages. -/

set_option autoImplicit false
set_option maxHeartbeats 48000000
set_option maxRecDepth 22000
noncomputable section

namespace ContinuousRectangleTilings.ActualDirectionalMoviePlan.Prepared

open ProjectedArray ScheduledMovieRealization
open scoped Classical

variable {P : Finset (Box 4)} {M : ℕ+} {movie : Fin 4}
  {U : ActualDirectionalMovieStartup P M movie} {R : ActualDirectionalPlanRequests}
  {K B0 : ℕ} {L : ActualDirectionalMoviePlan U R K B0}
  {ι : Type} [DecidableEq ι] {A : HalfOpenLatticeBox 4} {I : Finset ι}
  {B : ι → HalfOpenLatticeBox 4} {kind : ι → DirectionalHoleKind movie} {top : ℕ}
  {S : ScheduledDirectionalMovie P A I B movie M kind U.floor.bottom top L.ScheduledLength
    (L.machine.schedule.gap K) K (L.machine.schedule.maxWidth K B0) (L.machine.schedule.expansion B0)
    U.early.oldSide U.early.oldCount}
  {W : ScheduledMovieRealization S} {phase : Site 3} {clearance size : ℕ}
  (V : L.Prepared W phase clearance size)

private abbrev events (_ : L.Prepared W phase clearance size) := ActualOutsideMovieScalars.eventSlots K
private abbrev upperTag (V' : L.Prepared W phase clearance size) := upperCapEndpointTag M (events V') top
private abbrev capHoles (_ : L.Prepared W phase clearance size) := I.disjSum I
private abbrev capObstacle (_ : L.Prepared W phase clearance size) :=
  Sum.elim (fun p => projectedLatticeBox (W.physicalBox p) movie) (fun p => projectedLatticeBox (B p) movie)
private abbrev capGridCount (V' : L.Prepared W phase clearance size) := Fintype.card (MovieEndpointTag M (events V'))
private abbrev capGridTags (V' : L.Prepared W phase clearance size) := (Fintype.equivFin (MovieEndpointTag M (events V'))).symm
private abbrev capRow (V' : L.Prepared W phase clearance size) := movieEndpointRow ∘ capGridTags V'
private abbrev capColumn (V' : L.Prepared W phase clearance size) := movieEndpointColumn ∘ capGridTags V'

private def capGrid := V.grid.appendObstacles I (fun p => projectedLatticeBox (B p) movie) (fun p hp => by
  apply HalfOpenLatticeBox.SeparatedBy.symm
  apply (V.grid.originalAvoid p hp).symm.mono_endpoints
  intro j
  have hn := W.original_nested_physicalBox p (fun i => ((V.geom p hp).nested i).2.1) (movie.succAbove j)
  exact ⟨hn.1, hn.2.2⟩)

private abbrev ActualLookahead (T : UpperCapRecodingWindow S) :=
  UpperCapLookahead V.nativeCap T (fun p => projectedLatticeBox (B p) movie) L.lookWidth
    (max (B0 + 2 * L.lookWidth + (M : ℕ)) (W.expansion + L.lookWidth + 4 * L.D.capCoarse))

private abbrev ActualCapOutput {T : UpperCapRecodingWindow S} (Y : V.ActualLookahead T) :=
  UpperCapMachineOutput Y U.scale U.cap.aperture L.D.capArrays L.D.capPorts (U.cap.capGuard : ℤ)
    (capObstacle V) (capHoles V) ((M : ℕ) + 1) ((M : ℕ) + 1) L.machine.width L.machine.depth L.machine.side
    (L.rooms.roomMarginNeed L.machine.arrayGap) L.cap.arrayGap L.machine.spatial.reserveGap
    (capGridCount V) (capRow V) (capColumn V)

structure CapEmission (T : UpperCapRecodingWindow S) (attached : Option (Fin (events V))) where
  look : V.ActualLookahead T
  output : V.ActualCapOutput look
  machine : output.machine = V.grid.machine
  positive : 0 < output.ports.count
  held : ∀ p ∈ output.array.carriers,
    (arrayFootprint movie (output.array.atom p) U.scale).IsNestedIn (V.grid.room (upperTag V))
  heldPair : (output.array.carriers : Set (ArrayCarrier P)).Pairwise fun p q =>
    (arrayFootprint movie (output.array.atom p) U.scale).SeparatedBy
      (arrayFootprint movie (output.array.atom q) U.scale) (L.cap.arrayGap : ℤ)
  sourceHeld : ∀ p q, q ∈ output.array.carriers →
    (output.ports.footprint p).SeparatedBy (arrayFootprint movie (output.array.atom q) U.scale) (L.cap.space : ℤ)
  sourceBank : ∀ p j, (output.ports.footprint p).SeparatedBy (V.macroBank.box ((), j)) 0
  sourceEvent : ∀ p event, attached = some event → ∀ r,
    (output.ports.footprint p).SeparatedBy (V.grid.eventRoomEnvelope event true L.cap.eventPadding r) 0
  sourceFar : ∀ p, let c := output.ports.orientedParkingClip p
    (L.far : ℤ) ≤ c.footprint.lower c.normal - (projectedLatticeBox A movie).lower c.normal ∨
    (L.far : ℤ) ≤ (projectedLatticeBox A movie).upper c.normal - c.footprint.upper c.normal

theorem exists_capEmission (T : UpperCapRecodingWindow S) (attached : Option (Fin (events V))) :
    Nonempty (V.CapEmission T attached) := by
  obtain ⟨Y⟩ := V.lookahead T
  have hExpansion := V.expansion.trans L.expansion_eq
  have hWide (j : Fin 3) : (L.machine.ambient : ℤ) ≤
      (projectedLatticeBox A movie).upper j - (projectedLatticeBox A movie).lower j :=
    (Int.ofNat_le.mpr (L.machine.scheduleAmbient.trans V.size_le)).trans (V.ambient (movie.succAbove j))
  obtain ⟨hBase, hSpan, hNative⟩ :=
    L.cap.ambientFloorWithFar_bounds U.cap L.D.capCoarse L.far B0 L.capWidth L.runExpansion
  obtain ⟨_, _, hCut, hSpace⟩ := L.cap.ambientFloor_bounds U.cap L.D.capCoarse
  have hCapExtent : ∀ j, (L.cap.ambientFloor U.cap L.D.capCoarse : ℤ) ≤
      (projectedLatticeBox A movie).upper j - (projectedLatticeBox A movie).lower j :=
    fun j => (Int.ofNat_le.mpr (hBase.trans L.cap_ambient)).trans (hWide j)
  have hb := ActualMachineGridBankScalars.choose_bank_bounds M L.bankMesh U.machine L.machine.collars L.rooms B0
    L.machine.width L.machine.depth L.machine.exteriorFat L.machine.exteriorClearance
    L.machine.budget.numerics.sourceGuard L.machine.budget.numerics.ambientMinimum
  rw [← L.machine.spatial_eq] at hb
  obtain ⟨hBankDvd, _, _, _, hReserveBank, _⟩ := hb
  have hBankSpace := L.cap_space_reserve.trans hReserveBank
  let macroSide := ((L.D.sizing R K).bankCount U.early K + 1) *
    (L.machine.spatial.bankSide + (L.bankMesh : ℕ) * L.machine.spatial.bankGap)
  have hBankMacro : L.machine.spatial.bankGap ≤ macroSide :=
    ((Nat.le_mul_of_pos_left _ L.bankMesh.pos).trans (Nat.le_add_left _ _)).trans
      (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
  have hMacroPhase : (M : ℕ) ∣ macroSide :=
    (dvd_add (L.ordinary.hMeshM.trans (L.bank_period_ordinary.trans hBankDvd))
      (L.ordinary.hMeshM.trans (L.bank_period_ordinary.trans (dvd_mul_right _ _)))).trans (dvd_mul_left _ _)
  have hCutSpace : max (max U.cap.standaloneTop U.cap.attachedTop) (max U.cap.capPad L.D.capCoarse) ≤ L.cap.space :=
    by simpa only [max_comm U.cap.attachedTop U.cap.standaloneTop] using L.cap_space_floor
  have hCutSide : max (max U.cap.standaloneTop U.cap.attachedTop) (max U.cap.capPad L.D.capCoarse) ≤ L.machine.side :=
    hCutSpace.trans ((Nat.le_mul_of_pos_left L.cap.space (by decide : 0 < 2)).trans
      ((L.cap.roomSideFloor_bounds U.cap L.D.capCoarse).2.2.trans L.cap_side_base))
  let grow := max (L.capWidth + 4 * L.D.capCoarse + W.expansion)
    (max (B0 + 2 * L.lookWidth + (M : ℕ)) (W.expansion + L.lookWidth + 4 * L.D.capCoarse))
  have hGrow : 2 * grow + 6 * L.D.capCoarse + 1 ≤ L.machine.spatial.reserveGap := by
    simpa only [grow, hExpansion] using L.cap_look_reach
  have hReserveGrow : 6 * L.D.capCoarse + 1 + grow ≤ L.machine.spatial.reserveGap := by omega
  obtain ⟨Z, hMachine, hPorts, hHeld, hPair, hSrcHeld, hSrcBank, hSrcEvent, hSrcFar⟩ :=
    Y.emitWithActualEndpointGrid U.cap L.cap V.capGrid attached V.macroBank L.capFarEmit U.cap_standalone U.cap_attached
      V.geom (fun p hp => (V.geom p hp).nested) (fun p hp => ⟨.inr p, Finset.inr_mem_disjSum.mpr hp, rfl⟩)
      (by have h := V.card_le; omega) (U.cap_top.trans V.top_le) L.capCoarse_pos
      L.machine.sidePos L.cap_side hCutSide L.machine.sidePeriod L.cap_event_margin L.capPadding L.capPaddingPeriod
      L.cap_room_margin L.cap_far_margin (hCutSpace.trans (by have h := hBankSpace.trans hBankMacro; omega))
      (hBankSpace.trans hBankMacro) hMacroPhase (by have h := L.cap_bank_margin; omega)
      (by have h := L.cap_bank_margin; omega)
      (hReserveGrow.trans hReserveBank) hReserveGrow
      (fun j => ⟨(Int.ofNat_le.mpr (by simpa only [max_comm U.cap.attachedTop U.cap.standaloneTop] using hCut)).trans
          (hCapExtent j), (by exact_mod_cast hSpace : 2 * (L.cap.space : ℤ) ≤ (L.cap.ambientFloor U.cap L.D.capCoarse : ℤ)).trans
          (hCapExtent j)⟩)
      (fun j => (by exact_mod_cast hSpan.trans L.cap_ambient : 2 * (L.far : ℤ) + 2 * ((max U.cap.capPad L.far : ℕ) : ℤ) +
        (M : ℤ) ≤ (L.machine.ambient : ℤ)).trans (hWide j))
      (fun j => (by rw [hExpansion]; exact_mod_cast hNative.trans L.cap_ambient : 2 * (L.far : ℤ) + (B0 : ℤ) +
        2 * ((L.capWidth + 4 * L.D.capCoarse + W.expansion : ℕ) : ℤ) ≤ (L.machine.ambient : ℤ)).trans (hWide j))
  exact ⟨⟨Y, Z, hMachine, hPorts, hHeld, hPair, hSrcHeld, hSrcBank, hSrcEvent, hSrcFar⟩⟩

namespace CapEmission

variable {V} {T : UpperCapRecodingWindow S} {attached : Option (Fin (events V))}
  (E : V.CapEmission T attached)

abbrev Key := Fin E.output.ports.count

abbrev initialArray := E.output.array.waitingDual M

abbrev source := E.output.ports.orientedParkingClip

def bankKey : E.Key ↪ L.BankKey where
  toFun p := .inr (.inr ⟨p.val, p.isLt.trans_le (by
    simpa only [ActualOutsideMovieScalars.capPorts, ActualDirectionalCountedSources.sizing, zero_add]
      using E.output.ports.count_le)⟩)
  inj' := by
    intro p q h
    apply Fin.ext
    injection h with h'
    injection h' with h''
    exact congrArg (fun z : Fin ((L.D.sizing R K).capPorts) => z.val) h''

def initialState (guardGap slotsPerBirth arraysPerSlot : ℕ) (hGap : guardGap ≤ L.cap.arrayGap) :
    CausalOrdinaryArrayState V.grid.room true L.ordinary.mesh guardGap slotsPerBirth arraysPerSlot
      E.initialArray 0 E.initialArray :=
  E.output.actualInwardCapState V.capGrid L.ordinary.mesh guardGap slotsPerBirth arraysPerSlot E.held
    (fun _ hp _ hq hn => (E.heldPair hp hq hn).lower_gap (Int.ofNat_le.mpr hGap))

theorem sourceNested (p : E.Key) : (E.source p).footprint.IsNestedIn (projectedLatticeBox A movie) := by
  have hPad : U.cap.aperture ≤ U.cap.capPad :=
    (le_max_left _ _).trans U.cap_recoding_pad
  exact (E.output.oriented_parking_geometry U.cap.rodMinimum U.cap.minimumPort U.cap.rawBound U.cap.clearance
    U.cap.phasePad U.cap.separation U.cap_rod_aperture ((le_max_left _ _).trans U.cap_short) U.cap_raw_aperture
    (U.cap_rod_aperture.trans hPad) ((le_max_right _ _).trans ((le_max_right _ _).trans U.cap_recoding_pad))
    ((le_max_left _ _).trans ((le_max_right _ _).trans U.cap_recoding_pad))
    (Int.ofNat_le.mpr ((le_max_left _ _).trans U.cap_guard))
    (Int.ofNat_le.mpr ((le_max_right _ _).trans U.cap_guard)) (U.cap_aperture_pos.trans_le hPad)).1 p

theorem sourceStock
    (hGuard : max U.bankMinimum U.machine.clearance ≤ U.cap.capGuard)
    (hPad : U.machine.clearance ≤ U.cap.capPad) (p : E.Key) :
    L.sourceStock U.bankMinimum (projectedLatticeBox A movie) (E.source p) := by
  have ha : U.cap.aperture ≤ U.cap.capPad :=
    (le_max_left _ _).trans U.cap_recoding_pad
  have hc : U.cap.clearance ≤ U.cap.capPad :=
    ((le_max_left _ _).trans (le_max_right _ _)).trans U.cap_recoding_pad
  have hContact : U.cap.phasePad + (M : ℕ) ≤ U.cap.capPad :=
    ((le_max_right _ _).trans (le_max_right _ _)).trans U.cap_recoding_pad
  have hRod : stockRodMinimum U U.bankMinimum ≤ U.cap.aperture :=
    max_le (U.bank_terminal.trans U.terminal_cap_aperture) (max_le U.cap_rod_aperture U.machine_rod_cap)
  have hClear : stockRodClearance U U.bankMinimum ≤ U.cap.capPad :=
    max_le (U.bank_terminal.trans (U.terminal_cap_aperture.trans ha)) (max_le hc hPad)
  have hShort : max U.cutoff U.machine.terminalWidth ≤ U.cap.aperture :=
    max_le (U.terminal_cutoff.trans U.terminal_cap_aperture) U.terminal_cap_aperture
  have hClearGuard : stockRodClearance U U.bankMinimum ≤ U.cap.capGuard :=
    max_le ((le_max_left _ _).trans hGuard)
      (max_le ((le_max_left _ _).trans U.cap_guard) ((le_max_right _ _).trans hGuard))
  have hFar (q : E.Key) := (E.sourceFar q).imp
    ((Int.ofNat_le.mpr L.guard_far).trans ·) ((Int.ofNat_le.mpr L.guard_far).trans ·)
  exact E.output.actualCapOutletGeometry (U.cap_aperture_pos.trans_le ha) hRod hShort U.raw_cap
    (max_le (max_le (hRod.trans ha) hClear) (max_le U.cutoff_capPad hContact)) (Int.ofNat_le.mpr hClearGuard)
    (U.exterior_terminal.trans (U.terminal_cap_aperture.trans ha)) hFar p

end CapEmission

abbrev CapSourceKeys {T : UpperCapRecodingWindow S} (E : V.CapEmission T none) :=
  (Finset.univ : Finset E.Key)

structure StandaloneCap {T : UpperCapRecodingWindow S} (E : V.CapEmission T none) where
  face : T.window.upper = A.upper movie - (top : ℤ)
  left : S.finalOutsideCut ≤ T.window.lower
  parking : FixedRunParking M movie (projectedLatticeBox A movie) (V.CapSourceKeys E) E.source
    (bankObstacleKeys I) (W.bankObstacle V.grid.machine) L.rooms.laneGap L.machine.spatial.bankMargin
  clock : LiteralMovieChronology (-T.window.upper) (-T.window.lower) M
  count : clock.count = (V.CapSourceKeys E).card
  bridges : parking.UnaryParkingConnectors (P := P) clock count (-T.window.lower) U.cap.minWidth
  height_pos : 0 < clock.height
  parkedNested : ∀ p, (parking.parked p).footprint.IsNestedIn
    (V.bank.box (E.bankKey p, (parking.parked p).normal))
  inset : ∀ p, (parking.parked p).BankInset (V.bank.box (E.bankKey p, (parking.parked p).normal))
    L.machine.spatial.slack
  stage : PositiveArrayStage (projectedLatticeBox A movie).finsetCells E.initialArray E.initialArray
    (extrudedRegion movie (-T.window.upper) clock.height S.finalPhysicalBase ∪
      bridges.literalBridgeCells.filter (fun u => -T.window.upper ≤ u movie ∧ u movie < -T.window.lower))
    (-T.window.upper) clock.height

theorem exists_standaloneCap
    (hM : ∀ Q ∈ P, ∀ j, (Q j : ℕ) ∣ (M : ℕ))
    {T : UpperCapRecodingWindow S} (E : V.CapEmission T none)
    (hFace : T.window.upper = A.upper movie - (top : ℤ))
    (hLoc : ∀ c ∈ S.clusters, (S.band c).upper ≤ T.window.lower) :
    Nonempty (V.StandaloneCap E) := by
  have hTime0 : L.D.capPorts ≤ (L.D.sizing R K).portsPerCell U.early K := by
    dsimp only [ActualOutsideMovieScalars.portsPerCell, ActualDirectionalCountedSources.sizing]
    omega
  have hRec : S.recodingHeight = max 1 ((L.D.sizing R K).portsPerCell U.early K) * U.early.slot := by
    rw [V.recoding, RealizedMovieSizing.collar, ← L.machine.scheduleSources]
  have hTime : E.output.ports.count * U.cap.slot ≤ T.window.width := by
    rw [T.width, hRec]
    exact Nat.mul_le_mul (E.output.ports.count_le.trans (hTime0.trans (le_max_right _ _))) U.cap_slot
  have hPeriod : (M : ℕ) ∣ T.window.width := by
    rw [T.width, hRec]
    exact U.early.slot_period.trans (dvd_mul_left _ _)
  have hRoom (j : Fin 3) : (L.cap.positiveRoom : ℤ) ≤
      (projectedLatticeBox A movie).upper j - (projectedLatticeBox A movie).lower j :=
    (Int.ofNat_le.mpr ((L.cap.ambientFloor_bounds U.cap L.D.capCoarse).1.trans
      ((L.cap.ambientFloorWithFar_bounds U.cap L.D.capCoarse L.far B0 L.capWidth L.runExpansion).1.trans
        (L.cap_ambient.trans (L.machine.scheduleAmbient.trans V.size_le))))).trans (V.ambient (movie.succAbove j))
  have hSide : U.cap.rawBound + (M : ℕ) + 2 * L.machine.spatial.slack ≤ L.machine.spatial.bankSide :=
    (Nat.add_le_add_right (Nat.add_le_add_right U.cap_raw_machine _) _).trans L.park_width
  have hNativeCount : I.card + L.D.capArrays ≤ K + (L.D.sizing R K).arrayCount K + R.extraCapNative := by
    have hc := ((L.D.sizing R K).arrayCount_bounds K).2
    have ha : (L.D.sizing R K).upperArrays = L.D.capArrays := rfl
    have hi := V.card_le
    omega
  have hSourceCount : L.D.capPorts ≤ (L.D.sizing R K).bankCount U.early K := by
    dsimp only [ActualOutsideMovieScalars.bankCount, ActualOutsideMovieScalars.capPorts, ActualDirectionalCountedSources.sizing]
    omega
  have hLength : 0 < L.ScheduledLength := by
    have h := U.stage_pos
    unfold ScheduledLength
    omega
  have hHeld (p : ArrayCarrier P) (hp : p ∈ E.output.array.carriers) :
      (arrayFootprint movie (E.output.array.atom p) U.scale).IsNestedIn V.grid.machine := fun j =>
    ⟨((V.grid.roomNested (upperTag V) j).1).trans (E.held p hp j).1, (E.held p hp j).2.1,
      (E.held p hp j).2.2.trans (V.grid.roomNested (upperTag V) j).2.2⟩
  let outer := V.macroBank.withGap L.rooms.laneGap L.bank_local_gap
  have hKey (p : E.Key) : E.bankKey p ∈ (Finset.univ : Finset L.BankKey) := Finset.mem_univ _
  obtain ⟨F, C, hCount, D, hPos, hLeft, hNest, hShift, _, hStage⟩ :=
    E.output.actualStandaloneStableParking U.cap L.cap V.capGrid U.cap_timed L.capPark outer V.localBank
      V.bank_nested E.bankKey hKey L.machine.spatial.slack hLength E.positive
      (U.cap_top_pos.trans_le (U.cap_top.trans V.top_le)) hFace hLoc hM U.early.minimum_pos V.geom V.separated
      (fun p hp => ⟨.inr p, Finset.inr_mem_disjSum.mpr hp, rfl⟩)
      hHeld E.heldPair E.sourceHeld E.sourceBank U.cap_aperture_pos U.cap_rod_pos U.cap_rod_aperture
      (by simpa only [max_comm U.cap.transverse U.cap.minimumPort] using U.cap_short) U.cap_recoding_pad
      U.cap_guard U.cap_raw_aperture U.cap_needs U.cap_slot_period_floor hTime hPeriod hSide L.park_slack
      L.cap_clear_bank L.cap_local_gap (le_min U.min_cap U.scale_cap)
      (max_le_max L.physicalB0 le_rfl) (L.cap_native_clear.trans V.clear) L.capNativeGap L.cap_native_wall
      L.cap_native_reserve L.capGapSpace hNativeCount hSourceCount hRoom
  have hRawWidth (p : E.Key) (j : Fin 3) (hj : j ≠ (E.source p).normal) :
      (E.source p).footprint.upper j - (E.source p).footprint.lower j ≤ (U.cap.rawBound : ℤ) :=
    (E.output.ports.orientedParkingClip_transverse p j hj).2.trans (Int.ofNat_le.mpr U.cap_raw_aperture)
  refine ⟨⟨hFace, hLeft, F, C, hCount, D, hPos, hNest, ?_, hStage⟩⟩
  exact fun p => V.localBank.parked_transverseInset_of_selected_shift E.bankKey E.source hKey F
    L.machine.spatial.slack U.cap.rawBound hSide E.sourceNested hRawWidth hShift p

namespace StandaloneCap

variable {T : UpperCapRecodingWindow S} {E : V.CapEmission T none} (Z : V.StandaloneCap E)

abbrev capLanes := (V.CapSourceKeys E).biUnion fun p => (Z.parking.parked p).footprint.finsetCells

def priorStock
    (hGuard : max U.bankMinimum U.machine.clearance ≤ U.cap.capGuard)
    (hPad : U.machine.clearance ≤ U.cap.capPad) :
    PriorBankStock V.localBank L.machine.spatial.slack (L.sourceStock U.bankMinimum (projectedLatticeBox A movie)) Z.capLanes where
  Key := E.Key
  finiteKey := inferInstance
  address := E.bankKey
  original := E.source
  parked := Z.parking.parked
  source := E.sourceStock hGuard hPad
  key_mem := fun _ => Finset.mem_univ _
  nested := Z.parkedNested
  inset := Z.inset
  literalShape := fun p => ⟨Z.parking.shift p, Z.parking.normal_fixed p (Finset.mem_univ _), rfl, rfl⟩
  cover := rfl

end StandaloneCap

end ContinuousRectangleTilings.ActualDirectionalMoviePlan.Prepared
