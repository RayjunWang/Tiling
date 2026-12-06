import Theorems.RectangleTilingsActualCausalForwardBootstrap
import Theorems.RectangleTilingsBilateralOutsideStageReadback
import Theorems.RectangleTilingsCausalOrdinaryArrayState
import Theorems.RectangleTilingsCausalOrdinaryOwnership
import Theorems.RectangleTilingsCausalOutsideParkedGeometry
import Theorems.RectangleTilingsOrdinaryBankPhysicalAvoidance

/-! The actual forward chronology supplies its complete left input to the central machine. -/
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 16000
noncomputable section

namespace ContinuousRectangleTilings.StraightMovieBridge

abbrev LeftOutsideRetiming (P : Finset (Box 4)) (M : ℕ+) (movie : Fin 4)
    {start finish : ℤ} (C : LiteralMovieChronology start finish M) (edge : ℤ) (shortWidth : ℕ) : Prop :=
  ∀ {α : Type} (old : α → StraightMovieBridge M movie),
    (∀ p, (old p).arrival = edge) →
    edge ≡ start [ZMOD (M : ℤ)] →
    (∀ p j, j ≠ (old p).outgoing.normal →
      (shortWidth : ℤ) ≤ (old p).outgoing.footprint.upper j - (old p).outgoing.footprint.lower j) →
    (∀ p k, k < C.count → (old p).arrivalWidth ≤ (C.cell k).width) →
    ∃ Y : α → StraightMovieBridge M movie,
      (∀ p, (Y p).outgoing = (old p).outgoing ∧ (Y p).arrivalWidth = (old p).arrivalWidth ∧
        edge ≤ (Y p).arrival ∧ FiniteRegionTiling P (Y p).cells) ∧
      ∀ p, (Y p).arrival = (C.cell (actualCollectorReceive Y p)).lower ∧
        (Y p).arrivalWidth ≤ (C.cell (actualCollectorReceive Y p)).width

theorem exists_uniform_leftOutsideRetiming_four {P : Finset (Box 4)}
    (hP : TwoAxisCondition P) (M : ℕ+) (movie : Fin 4)
    (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)) :
    ∃ transverse : ℕ, 0 < transverse ∧
      ∀ {start finish : ℤ} (C : LiteralMovieChronology start finish M) (edge : ℤ) (shortWidth : ℕ),
        C.count = 3 * (M : ℕ) → edge ≤ start → transverse ≤ shortWidth →
        LeftOutsideRetiming P M movie C edge shortWidth := by
  obtain ⟨transverse, hTrans, compile⟩ := exists_uniform_outsideFamilyCollectorSlots_four hP M movie hM
  refine ⟨transverse, hTrans, ?_⟩
  intro start finish C edge shortWidth hCount hStart hShort α old hAt hPhase hWidth hSlots
  obtain ⟨Y, hRead, hTerminal⟩ := compile old edge hAt C true hCount hStart hPhase
    (fun p j hj => (Int.ofNat_le.mpr hShort).trans (hWidth p j hj)) hSlots
  exact ⟨Y, fun p => ⟨(hRead p).1, (hRead p).2.1, (hRead p).2.2.1, (hRead p).2.2.2.1⟩, hTerminal⟩

end ContinuousRectangleTilings.StraightMovieBridge

namespace ContinuousRectangleTilings.ScheduledMovieRealization

open ProjectedArray OutsideCellBatch StraightMovieBridge
open scoped Classical BigOperators

variable {ι τ : Type} [DecidableEq ι] {P : Finset (Box 4)} {A : HalfOpenLatticeBox 4}
  {I : Finset ι} {B : ι → HalfOpenLatticeBox 4} {movie : Fin 4} {M bankMesh : ℕ+}
  {kind : ι → DirectionalHoleKind movie} {bottom top length gap countBound maxWidth expansion a K : ℕ}
  {S : ScheduledDirectionalMovie P A I B movie M kind bottom top length gap countBound maxWidth expansion a K}
  (W : ScheduledMovieRealization S)
  {phase : Site 3} {keys : Finset τ} {machine : HalfOpenLatticeBox 3} {side bankGap bankMargin : ℕ}
  (bank : PreselectedTransverseLanes bankMesh phase (projectedLatticeBox A movie) keys
    (bankObstacleKeys I) (W.bankObstacle machine) side bankGap bankMargin)
  {centerStart centerFinish : ℤ} (C : LiteralMovieChronology centerStart centerFinish M)
  {events : ℕ} (room : MovieEndpointTag M events → HalfOpenLatticeBox 3)

structure ActualLeftOutsideData (α : Type) [Fintype α]
    (scale arrayGap arrayCount sourceCount cutoff minimum pad rawBound sourceGuard
      rodMinimum rodClearance exteriorMinimum : ℕ) (leftRuns : Finset (Site 4)) where
  left : ArrayBoundary P movie scale
  placement : EndpointArrayPlacement room false arrayGap left
  arrayCount_le : left.carriers.card ≤ arrayCount
  sourceCount_le : Fintype.card α ≤ sourceCount
  original : α → StraightMovieBridge M movie
  parked : α → StraightMovieBridge M movie
  address : α ↪ τ
  key_mem : ∀ p, address p ∈ keys
  parked_in_bank : ∀ p, let clip := (parked p).outgoing
    clip.footprint.IsNestedIn (bank.box (address p, clip.normal))
  parked_geometry : ∀ p, OutsidePortGeometry (projectedLatticeBox A movie) (parked p).outgoing
    cutoff minimum pad rawBound sourceGuard rodMinimum rodClearance exteriorMinimum
  original_base : ∀ p, (original p).outgoing.footprint.finsetCells ⊆ (projectedLatticeBox A movie).finsetCells
  early : ∀ p, (original p).arrival + ((original p).arrivalWidth : ℤ) ≤ S.time.lo ∧ (parked p).cut ≤ S.time.lo
  terminal : ∀ p, (parked p).arrival = (C.cell (actualCollectorReceive parked p)).lower ∧
    (parked p).arrivalWidth ≤ (C.cell (actualCollectorReceive parked p)).width
  terminalWidth : ∀ p, minimum ≤ (parked p).arrivalWidth ∧ (parked p).arrivalWidth ≤ rawBound
  positive : ∀ p, ((original p).cells ∪ (parked p).cells) ⊆ A.finsetCells ∧
    FiniteRegionTiling P ((original p).cells ∪ (parked p).cells)
  internal : ∀ p, Disjoint (original p).cells (parked p).cells
  pair : Pairwise fun p q => Disjoint ((original p).cells ∪ (parked p).cells) ((original q).cells ∪ (parked q).cells)
  owned : ((Finset.univ : Finset α).biUnion fun p => (original p).cells ∪ (parked p).cells) ∩ W.wrappedPhysical =
    leftRuns
  stage : let base := (projectedLatticeBox A movie).finsetCells
    PositiveArrayStage base (ArrayBoundary.empty P movie scale) left
      ((W.wrappedPhysical ∪ Finset.univ.biUnion (fun p => (original p).cells ∪ (parked p).cells)) ∩
        extrudedRegion movie (A.lower movie) S.leftHeight base) (A.lower movie) S.leftHeight
  sourceCharge : ∀ p,
    finiteRegionCharge P (original p).outgoing.movieCells + finiteRegionCharge P (parked p).incoming.movieCells = 0
  totalCharge :
    finiteRegionCharge P ((Finset.univ.biUnion (fun p => (original p).cells ∪ (parked p).cells)) ∩
      extrudedRegion movie (A.lower movie) S.leftHeight (projectedLatticeBox A movie).finsetCells) =
      ∑ p, finiteRegionCharge P (original p).outgoing.movieCells

include bank C room in
theorem exists_actualLeftOutsideData_from_ownedCells
    (hP : TwoAxisCondition P) (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ))
    (F : S.ForwardEventChronology)
    (D : ∀ k : Fin F.timeline.count, OutsideCellBatch F.timeline movie (projectedLatticeBox A movie).finsetCells k)
    {ports : ℕ} {address : Fin F.timeline.count × Fin ports ↪ τ}
    (cert : ∀ k, FixedBankCertificate (P := P) bank address (D k))
    {scale mesh stateGap arrayGap slotsPerBirth arraysPerSlot arrayCount sourceCount cutoff minimum pad rawBound
      sourceGuard rodMinimum rodClearance exteriorMinimum : ℕ}
    (state : ℕ → ArrayBoundary P movie scale)
    (hInitial : state 0 = ArrayBoundary.empty P movie scale)
    (hState : CausalOrdinaryArrayState room false mesh stateGap slotsPerBirth arraysPerSlot (ArrayBoundary.empty P movie scale)
      F.timeline.count (state F.timeline.count))
    (hGap : arrayGap ≤ stateGap)
    (hArrayCount : F.timeline.count * slotsPerBirth * arraysPerSlot ≤ arrayCount)
    (hSourceCount : Fintype.card (Key D) ≤ sourceCount)
    (hCells : ∀ k : Fin F.timeline.count,
      CellPositive W.wrappedPhysical (priorFootprint D k.val) (D k) (state k.val) (state (k.val + 1)))
    (leftRuns : Finset (Site 4))
    (cellOwner : Fin F.timeline.count → Finset (Site 4))
    (hOwner : ∀ k, (D k).channelCells ∩ W.wrappedPhysical = cellOwner k)
    (hRuns : Finset.univ.biUnion cellOwner = leftRuns)
    (stock : ∀ p : Key D, OutsidePortGeometry (projectedLatticeBox A movie) (originalAt D p).outgoing
      cutoff minimum pad rawBound sourceGuard rodMinimum rodClearance exteriorMinimum)
    (hArrival : ∀ p : Key D, (parkedAt D p).arrival = S.time.lo)
    (hArrivalWidth : ∀ p : Key D, minimum ≤ (parkedAt D p).arrivalWidth ∧ (parkedAt D p).arrivalWidth ≤ rawBound)
    (hCenterCount : C.count = 3 * (M : ℕ)) (hCenterStart : S.time.lo ≤ centerStart)
    (hCenterPhase : S.time.lo ≡ centerStart [ZMOD (M : ℤ)]) (hCenterFinish : centerFinish ≤ A.upper movie)
    (hCenterWidth : ∀ p : Key D, ∀ k < C.count, (parkedAt D p).arrivalWidth ≤ (C.cell k).width)
    (hMargin : rodClearance ≤ bankMargin) (hBottom : (M : ℕ) ∣ bottom)
    (bootstrap : PositiveArrayStage (projectedLatticeBox A movie).finsetCells
      (ArrayBoundary.empty P movie scale) (ArrayBoundary.empty P movie scale)
      (W.wrappedPhysical ∩ extrudedRegion movie (A.lower movie) (bottom + S.initialOutsideWidth)
        (projectedLatticeBox A movie).finsetCells) (A.lower movie) (bottom + S.initialOutsideWidth))
    (retime : LeftOutsideRetiming P M movie C S.time.lo (max cutoff minimum)) :
    ∃ X : ActualLeftOutsideData W bank C room (Key D) scale arrayGap arrayCount sourceCount cutoff minimum pad
        rawBound sourceGuard rodMinimum rodClearance exteriorMinimum leftRuns,
      X.address = FixedBankCertificate.familyKey cert ∧ X.original = originalAt D := by
  let base := projectedLatticeBox A movie
  let old := parkedAt D
  let addr := FixedBankCertificate.familyKey cert
  have hOldGeometry (p : Key D) : OutsidePortGeometry base (old p).outgoing
      cutoff minimum pad rawBound sourceGuard rodMinimum rodClearance exteriorMinimum :=
    (FixedBankCertificate.collector_retimedGeometry cert hMargin stock old (fun _ => rfl) true p).2
  obtain ⟨Y, hY, hTerminal⟩ := retime old hArrival hCenterPhase (fun p j hj => ((hOldGeometry p).collector.short_widths j hj).1)
    hCenterWidth
  have hOut (p) := (hY p).1
  have hArrive (p) := (hY p).2.2.1
  have hPositive (p) := (hY p).2.2.2
  have hBank (p) := FixedBankCertificate.collector_retimedGeometry cert hMargin stock Y hOut true p
  have hDim (p : Key D) : (Y p).outgoing.footprint.IsNestedIn (bank.box (addr p, (Y p).outgoing.normal)) :=
    (hBank p).1
  have hKey (p : Key D) : addr p ∈ keys := (cert p.1).key_mem p.2
  have hYBase (p : Key D) : (Y p).outgoing.footprint.finsetCells ⊆ base.finsetCells :=
    (hDim p).finsetCells_subset.trans (bank.nested _ (hKey p)).finsetCells_subset
  have hStart : A.lower movie ≤ S.initialOutsideCut :=
    (le_add_of_nonneg_right (Int.natCast_nonneg bottom)).trans S.initialOutsideCut_bounds.1
  have hCenter : centerStart ≤ centerFinish := by
    have h := C.cut_mono (Nat.zero_le C.count) le_rfl
    rwa [C.origin, C.final] at h
  have hEnd : S.time.lo ≤ A.upper movie := hCenterStart.trans (hCenter.trans hCenterFinish)
  have hYEnd (p : Key D) : (Y p).arrival + ((Y p).arrivalWidth : ℤ) ≤ A.upper movie := by
    have hIndex : actualCollectorReceive Y p < C.count :=
      hCenterCount.symm ▸ (collectorPhaseIndex M (Y p).incoming.phaseGroup).isLt
    have hSlot := hTerminal p
    have hCast := (C.cell (actualCollectorReceive Y p)).width_cast
    have hLast := (C.cell_bounds hIndex).2.trans hCenterFinish
    omega
  have hOldDis (p : Key D) : Disjoint (old p).cells W.wrappedPhysical :=
    W.bankBridge_avoids_actualPhysical bank (hKey p) (old p) ((cert p.1).parked_in_bank p.2) false
  have hNewDis (p : Key D) : Disjoint (Y p).cells W.wrappedPhysical :=
    W.bankBridge_avoids_actualPhysical bank (hKey p) (Y p) (hDim p) false
  have hOriginalOwner :
      (Finset.univ.biUnion fun p : Key D => (originalAt D p).cells) ∩ W.wrappedPhysical = leftRuns := by
    rw [← hRuns, ← whole_channels_owned_by_cell D W.wrappedPhysical cellOwner hOwner]
    ext u
    constructor
    · intro hu
      obtain ⟨hx, hp⟩ := Finset.mem_inter.mp hu
      obtain ⟨p, _, h⟩ := Finset.mem_biUnion.mp hx
      exact Finset.mem_inter.mpr ⟨Finset.mem_biUnion.mpr ⟨p, Finset.mem_univ _, Finset.mem_union_left _ h⟩, hp⟩
    · intro hu
      obtain ⟨hx, hp⟩ := Finset.mem_inter.mp hu
      obtain ⟨p, _, h⟩ := Finset.mem_biUnion.mp hx
      rcases Finset.mem_union.mp h with h | h
      · exact Finset.mem_inter.mpr ⟨Finset.mem_biUnion.mpr ⟨p, Finset.mem_univ _, h⟩, hp⟩
      · exact (Finset.disjoint_left.mp (hOldDis p) h hp).elim
  have hOwned :
      (Finset.univ.biUnion fun p : Key D => (originalAt D p).cells ∪ (Y p).cells) ∩ W.wrappedPhysical = leftRuns := by
    rw [← hOriginalOwner]
    ext u
    constructor
    · intro hu
      obtain ⟨hx, hp⟩ := Finset.mem_inter.mp hu
      obtain ⟨p, _, h⟩ := Finset.mem_biUnion.mp hx
      rcases Finset.mem_union.mp h with h | h
      · exact Finset.mem_inter.mpr ⟨Finset.mem_biUnion.mpr ⟨p, Finset.mem_univ _, h⟩, hp⟩
      · exact (Finset.disjoint_left.mp (hNewDis p) h hp).elim
    · intro hu
      obtain ⟨hx, hp⟩ := Finset.mem_inter.mp hu
      obtain ⟨p, _, h⟩ := Finset.mem_biUnion.mp hx
      exact Finset.mem_inter.mpr ⟨Finset.mem_biUnion.mpr ⟨p, Finset.mem_univ _, Finset.mem_union_left _ h⟩, hp⟩
  obtain ⟨output, hPhase, hWhole⟩ := W.wholeForward_from_actualBottomBootstrap F D state hInitial hCells
    Y hOut hArrive (fun R hR => hM R hR movie) hBottom bootstrap
  obtain ⟨storedPlace, _⟩ := hState.placement
  let place : EndpointArrayPlacement room false arrayGap (state F.timeline.count) :=
    { storedPlace with sameRoomSeparated := fun _ hp _ hq hn he =>
        (storedPlace.sameRoomSeparated hp hq hn he).lower_gap (Int.ofNat_le.mpr hGap) }
  have hPhase' : (state F.timeline.count).PhaseMatched M output :=
    ⟨hPhase.1.symm, fun p hp => (hPhase.2 p (hPhase.1.symm ▸ hp)).symm⟩
  obtain ⟨hTile, hPair⟩ := FixedBankCertificate.collector_channels cert Y hOut hPositive
  refine ⟨{
    left := output
    placement := place.transfer hPhase'
    arrayCount_le := ?_
    sourceCount_le := hSourceCount
    original := originalAt D
    parked := Y
    address := addr
    key_mem := hKey
    parked_in_bank := hDim
    parked_geometry := fun p => (hBank p).2
    original_base := fun p => (cert p.1).original_inside p.2
    early := ?_
    terminal := hTerminal
    terminalWidth := fun p => (hY p).2.1.symm ▸ hArrivalWidth p
    positive := ?_
    internal := ?_
    pair := hPair
    owned := hOwned
    stage := hWhole
    sourceCharge := FixedBankCertificate.collector_channel_charge cert Y hOut hP hM
    totalCharge := FixedBankCertificate.collector_outside_clip_charge cert Y hOut hPositive hArrive hP hM
      (A.lower movie) S.leftHeight hStart S.leftHeight_end }, rfl, rfl⟩
  · rw [hPhase.1]
    exact hState.total_count.trans (by simpa only [ArrayBoundary.empty, Finset.card_empty, Nat.zero_add] using hArrayCount)
  · intro p
    have hCell := F.timeline.cell_bounds p.1.isLt
    exact ⟨((D p.1).original_end p.2).trans hCell.2, by
      rw [StraightMovieBridge.cut, hOut p]
      exact ((D p.1).parked_cut p.2).trans hCell.2⟩
  · intro p
    have hCell := F.timeline.cell_bounds p.1.isLt
    refine ⟨Finset.union_subset ?_ ?_, hTile p⟩
    · exact (originalAt D p).cells_subset_ambientBox A
        (hStart.trans (hCell.1.trans ((D p.1).original_start p.2)))
        (((D p.1).original_end p.2).trans (hCell.2.trans hEnd)) ((cert p.1).original_inside p.2)
    · apply (Y p).cells_subset_ambientBox A _ (hYEnd p) (hYBase p)
      rw [hOut p]
      exact hStart.trans (hCell.1.trans ((D p.1).parked_start p.2))
  · intro p
    have hApart := (cert p.1).original_avoids_bank p.2 (addr p) (hKey p) (Y p).outgoing.normal
    exact (originalAt D p).disjoint_of_lane_disjoint (Y p) (hApart.symm.mono_right (hDim p).finsetCells_subset)

end ContinuousRectangleTilings.ScheduledMovieRealization
