import Theorems.RectangleTilingsPreparedRightChronologyAddress
import Theorems.RectangleTilingsPreparedActualOutsideHalves
import Theorems.RectangleTilingsOwnedCausalOrdinaryTail
import Theorems.RectangleTilingsActualStableRightLedger
import Theorems.RectangleTilingsOutsideCellRetimingBefore
import Theorems.RectangleTilingsActualOutsideStock
import Theorems.RectangleTilingsPreparedForwardOrdinary

/-! The actual cap prefix provides a stationary seed for the finite
right suffix. Both cap branches use the original schedule and terminate
at the same literal center cut. -/
set_option autoImplicit false
set_option maxHeartbeats 20000000
set_option maxRecDepth 17000
noncomputable section

namespace ContinuousRectangleTilings.ActualDirectionalMoviePlan.Prepared

open ProjectedArray OutsideCellBatch ScheduledMovieRealization StraightMovieBridge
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
  (V : L.Prepared W phase clearance size) (pack : InwardRunPackets (W := W) (L := L))

private abbrev rightBase (_ : L.Prepared W phase clearance size) := projectedLatticeBox A movie

abbrev backwardOwner (c : ↥S.backwardEvents) : Finset (Site 4) :=
  S.protectedRunSourceRegion S.towardCollector pack.source c.val

structure RightCapProgram (F : S.BackwardEventChronology) (n : ℕ) (hn : n ≤ F.timeline.count)
    (α : Type) [Fintype α] where
  cap : ArrayBoundary P movie U.scale
  initial : ArrayBoundary P movie U.scale
  state : CausalOrdinaryArrayState V.grid.room true L.ordinary.mesh L.ordinary.arrayGap (2 * K)
    L.D.ordinary.arrayBound cap n initial
  cap_count : cap.carriers.card ≤ (L.D.sizing R K).upperArrays
  cap_obstacles : ∀ p ∈ cap.carriers,
    (arrayFootprint movie (cap.atom p) U.scale).IsNestedIn
      (V.grid.room (upperCapEndpointTag M (ActualOutsideMovieScalars.eventSlots K) top))
  cap_separated : (cap.carriers : Set (ArrayCarrier P)).Pairwise fun p q =>
    (arrayFootprint movie (cap.atom p) U.scale).SeparatedBy (arrayFootprint movie (cap.atom q) U.scale) (L.cap.arrayGap : ℤ)
  capRuns : Finset (Site 4)
  cap_ownership : capRuns =
    (Finset.univ : Finset (Fin n)).biUnion fun k => (F.tag k.val).elim ∅ (backwardOwner pack)
  ledger : W.StableRightCapLedger V.bank (F.timeline.cut n) α U.cutoff U.machine.terminalWidth U.machine.phasePad
    U.machine.rawBound L.machine.budget.numerics.sourceGuard U.machine.rodMinimum U.machine.clearance
    U.machine.exteriorMinimum capRuns
  keys_side : ∀ p, ∃ key, ledger.key p = Sum.inr key
  keys_apart : ∀ p q, ledger.key p ≠ backwardTailAddress F n hn q
  lanes : Finset (Site 3)
  bank_stock : PriorBankStock V.localBank L.machine.spatial.slack (L.sourceStock U.bankMinimum (rightBase V)) lanes
  bank_stock_apart : ∀ p q, bank_stock.address p ≠ backwardTailAddress F n hn q
  suffix_stationary : ∀ (lo : ℤ) (height : ℕ), F.timeline.cut n ≤ lo → lo + (height : ℤ) ≤ -S.outsideStart →
    let capWorld := Finset.univ.biUnion fun p => (ledger.original p).cells ∪ (ledger.parked p).cells
    maskedMovieSlice movie (lo - 1) capWorld (rightBase V).finsetCells = lanes ∧
      capWorld ∩ extrudedRegion movie lo height (rightBase V).finsetCells = extrudedRegion movie lo height lanes
  seedWorld : Finset (Site 4)
  seed : RightEdgeStageSource M (rightBase V).finsetCells seedWorld initial (F.timeline.cut n)
  seed_matches :
    let capWorld := Finset.univ.biUnion fun p => (ledger.original p).cells ∪ (ledger.parked p).cells
    maskedMovieSlice movie (F.timeline.cut n - 1) seedWorld (rightBase V).finsetCells =
      maskedMovieSlice movie (F.timeline.cut n - 1) (reflectRegion movie 0 W.wrappedPhysical ∪ capWorld) (rightBase V).finsetCells
  outerPrefix : ∀ (Y : α → StraightMovieBridge M movie),
    (∀ p, (Y p).outgoing = (ledger.parked p).outgoing) →
    (∀ p, -S.outsideStart ≤ (Y p).arrival) →
    (∀ p, ((Y p).cells.filter fun u => u movie < -S.outsideStart) =
      ((ledger.parked p).cells.filter fun u => u movie < -S.outsideStart)) →
    let capWorld := Finset.univ.biUnion fun p => (ledger.original p).cells ∪ (Y p).cells
    reflectRegion movie 0 capWorld ⊆ A.finsetCells →
    ∃ input : ArrayBoundary P movie U.scale, ∃ height : ℕ,
      input.PhaseMatched M (initial.waitingDual M) ∧
      -(F.timeline.cut n) + (height : ℤ) = A.upper movie ∧
      PositiveArrayStage (rightBase V).finsetCells input (ArrayBoundary.empty P movie U.scale)
        ((W.wrappedPhysical ∪ reflectRegion movie 0 capWorld) ∩
          extrudedRegion movie (-(F.timeline.cut n)) height (rightBase V).finsetCells)
        (-(F.timeline.cut n)) height

variable {V pack} {F : S.BackwardEventChronology} {n : ℕ} {hn : n ≤ F.timeline.count} {α : Type} [Fintype α]
  (Z : RightCapProgram V pack F n hn α)

abbrev RightCapProgram.world :=
  Finset.univ.biUnion fun p => (Z.ledger.original p).cells ∪ (Z.ledger.parked p).cells

def BackwardOrdinaryCellBuilder : Prop :=
    let C := F.timeline.drop n hn
    let base := (rightBase V).finsetCells
    let physical := reflectRegion movie 0 W.wrappedPhysical ∪ Z.world
    let tag (k : ℕ) := F.tag (n + k)
    let batchGood (k : Fin C.count) (D : OutsideCellBatch C movie base k) :=
      Nonempty (OwnedBankCell (P := P) V.localBank (backwardTailAddress F n hn)
        (L.sourceStock U.bankMinimum (rightBase V)) U.machine.terminalWidth L.machine.spatial.slack
        (reflectRegion movie 0 W.wrappedPhysical) ((tag k.val).elim ∅ (fun c => reflectRegion movie 0 (backwardOwner pack c))) D)
    let stateGood (k : ℕ) (held : ArrayBoundary P movie U.scale) :=
      Nonempty (CausalOrdinaryArrayState V.grid.room true L.ordinary.mesh L.ordinary.arrayGap
        (2 * K) L.D.ordinary.arrayBound Z.cap (n + k) held)
    let valid (k : Fin C.count) (D : OutsideCellBatch C movie base k) (after : ArrayBoundary P movie U.scale) :=
      (tag k.val = none → D.count = 0) ∧ D.StrictAtRight ∧ batchGood k D ∧ stateGood (k.val + 1) after
    ∀ (D : ∀ k : Fin C.count, OutsideCellBatch C movie base k)
      (state : ℕ → ArrayBoundary P movie U.scale) (k : Fin C.count) (c : ↥S.backwardEvents),
      tag k.val = some c → state 0 = Z.initial → stateGood k.val (state k.val) →
      (∀ j : Fin C.count, j.val < k.val → valid j (D j) (state (j.val + 1)) ∧
        CellPositive physical (priorFootprint D j.val) (D j) (state j.val) (state (j.val + 1))) →
      ∃ batch : OutsideCellBatch C movie base k, ∃ after : ArrayBoundary P movie U.scale,
        batch.StrictAtRight ∧ batchGood k batch ∧ stateGood (k.val + 1) after ∧
        CellPositive physical (priorFootprint D k.val) batch (state k.val) after


theorem producesRight_of_backwardOrdinaryCells
    (hP : TwoAxisCondition P) (hM : ∀ Q ∈ P, ∀ j, (Q j : ℕ) ∣ (M : ℕ))
    (hMargin : U.machine.clearance ≤ L.machine.spatial.bankMargin)
    (retime : RightOutsideRetiming P M movie V.center (-S.outsideStart) (max U.cutoff U.machine.terminalWidth))
    (build : BackwardOrdinaryCellBuilder Z) : Prepared.producesRight L V pack := by
  have hLength : 0 < L.ScheduledLength := by
    change 0 < U.machine.fullMovieLength L.machine.clock.middle
    rw [← L.machine.scheduleClock]
    exact L.machine.schedule.length_pos
  have hCollar : 0 < S.recodingHeight := by
    rw [V.recoding, RealizedMovieSizing.collar]
    exact Nat.mul_pos (Nat.zero_lt_one.trans_le (le_max_left _ _)) U.early.slot_pos
  let T := F.timeline.drop n hn
  let address := backwardTailAddress F n hn
  let owner := backwardOwner pack
  let cellOwner (k : Fin T.count) := (F.tag (n + k.val)).elim ∅ owner
  have hPeriod := fun Q hQ => hM Q hQ movie
  obtain ⟨D, state, hInitial, hHistory⟩ :=
    W.exists_ownedCausalBackwardOrdinaryTail V.localBank V.grid.room Z.cap Z.initial F n hn address
      (L.sourceStock U.bankMinimum (rightBase V)) U.machine.terminalWidth L.machine.spatial.slack
      owner hLength hCollar U.early.minimum B0 clearance V.geom V.separated V.charge hPeriod Z.world
      Z.seedWorld Z.lanes ⟨Z.state⟩ Z.suffix_stationary Z.seed Z.seed_matches build
  let cert := fun k => ((hHistory k).1.2.2.1).some
  let bankCert := fun k => FixedBankCertificate.withLanes (L := V.localBank) V.bank rfl (cert k).bank
  have hEnd : CausalOrdinaryArrayState V.grid.room true L.ordinary.mesh L.ordinary.arrayGap (2 * K)
      L.D.ordinary.arrayBound Z.cap (n + T.count) (state T.count) := by
    by_cases h : T.count = 0
    · simpa only [h, Nat.add_zero, hInitial] using Z.state
    · let last : Fin T.count := ⟨T.count - 1, by omega⟩
      have hLast : last.val + 1 = T.count := by dsimp only [last]; omega
      exact hLast ▸ ((hHistory last).1.2.2.2).some
  have hIndex : n + T.count = F.timeline.count := by
    change n + (F.timeline.count - n) = F.timeline.count
    exact Nat.add_sub_of_le hn
  have hArrays : (state T.count).carriers.card ≤ (L.D.sizing R K).arrayCount K := by
    refine hEnd.total_count.trans ((Nat.add_le_add Z.cap_count ?_).trans ((L.D.sizing R K).arrayCount_bounds K).2)
    have h := Nat.mul_le_mul_right L.D.ordinary.arrayBound (Nat.mul_le_mul_right (2 * K) F.endpoint_count_le)
    simpa only [hIndex, ActualOutsideMovieScalars.eventSlots, ActualDirectionalCountedSources.sizing, Nat.mul_assoc] using h
  have hApart (p : α) (q : Key D) : Z.ledger.key p ≠ FixedBankCertificate.familyKey bankCert q := by
    exact Z.keys_apart p _
  have hSources : Fintype.card (α ⊕ Key D) ≤ (L.D.sizing R K).bankCount U.early K := by
    let e : (α ⊕ Key D) ↪ L.BankKey := ⟨Sum.elim Z.ledger.key (FixedBankCertificate.familyKey bankCert), by
      rintro (p | p) (q | q) he
      · exact congrArg Sum.inl (Z.ledger.key.injective he)
      · exact (hApart p q he).elim
      · exact (hApart q p he.symm).elim
      · exact congrArg Sum.inr ((FixedBankCertificate.familyKey bankCert).injective he)⟩
    rw [← (L.D.sizing R K).bankCount_exact U.early K]
    exact Fintype.card_le_of_injective e e.injective
  have hOwner (k : Fin T.count) :
      (D k).channelCells ∩ reflectRegion movie 0 W.wrappedPhysical = reflectRegion movie 0 (cellOwner k) := by
    have H := (cert k).ownership
    change _ = (F.tag (n + k.val)).elim ∅ (fun c => reflectRegion movie 0 (owner c)) at H
    cases h : F.tag (n + k.val) with
    | none => simpa only [cellOwner, h, Option.elim_none, reflectRegion, Finset.map_empty] using H
    | some c => simpa only [cellOwner, h, Option.elim_some] using H
  have hOwners : Z.capRuns ∪ Finset.univ.biUnion cellOwner = pack.backwardRegion := by
    rw [Z.cap_ownership]
    ext u
    have h := Finset.ext_iff.mp (F.channelOwner_prefix_tail n hn owner) u
    simpa only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and,
      InwardRunPackets.backwardRegion, cellOwner, owner, backwardOwner] using h
  have hStart : -A.upper movie ≤ F.timeline.cut n := by
    have ht := F.timeline.cut_mono (Nat.zero_le n) hn
    rw [F.timeline.origin] at ht
    exact (neg_le_neg (S.finalOutsideCut_bounds.2.trans (sub_le_self _ (Int.natCast_nonneg _)))).trans ht
  have hFinish : F.timeline.cut n ≤ -S.outsideStart := by
    have ht := F.timeline.cut_mono hn le_rfl
    rwa [F.timeline.final] at ht
  have hCenter : A.lower movie ≤ V.time.left.upper := by
    have ht := S.time.within.1
    have hp := V.center_left
    have hb : (0 : ℤ) ≤ U.floor.bottom := Int.natCast_nonneg _
    omega
  let final := (state T.count).waitingDual M
  obtain ⟨storedPlace, _⟩ := hEnd.placement
  let place : EndpointArrayPlacement V.grid.room true L.machine.arrayGap final :=
    { storedPlace with sameRoomSeparated := fun _ hp _ hq hn he =>
        (storedPlace.sameRoomSeparated hp hq hn he).lower_gap (Int.ofNat_le.mpr L.ordinary_room_gap) }
  have hResult := W.exists_actualRightOutsideData_from_stable_upper_and_tail V.bank V.center V.grid.room
    hP hM T D bankCert Z.ledger hApart (fun p => (cert p.1).parkedArrival p.2)
    (fun p => (cert p.1).parkedWidth p.2) hStart hFinish pack.backwardRegion cellOwner hOwner hOwners final place
    hArrays hSources hMargin U.raw_terminal
    (fun p => L.sourceStock_for_machine ((cert p.1).originalStock p.2))
    V.center_count hCenter (fun k hk => (le_max_right _ _).trans (V.center_width k hk)) retime
  obtain ⟨right, hCapKey, hTailKey⟩ := hResult (fun capY tailY hCapOut hCapArrival hKeep hTailOut hTailArrival hInside => by
    obtain ⟨input, height, hPhase, hEndTime, hUpper⟩ := Z.outerPrefix capY hCapOut hCapArrival hKeep hInside
    let newWorld := reflectRegion movie 0 W.wrappedPhysical ∪
      Finset.univ.biUnion (fun p => (Z.ledger.original p).cells ∪ (capY p).cells)
    have hCells (k : Fin T.count) :
        CellPositive newWorld (priorFootprint D k.val) (D k) (state k.val) (state (k.val + 1)) :=
      (hHistory k).2.congr_before (fun x hx => (capChannelUnion_agree_before _ _ _ _ hKeep _ x hx).symm)
    have hAll : (Finset.univ : Finset α).disjSum (Finset.univ : Finset (Key D)) = Finset.univ := by
      ext p
      cases p <;> simp only [Finset.mem_disjSum, Finset.mem_univ, true_and] <;> simp
    rw [← hInitial] at hPhase
    simpa only [hAll] using W.wholeBackward_from_actualUpperPrefix T (neg_neg _).symm D state Finset.univ
      Z.ledger.original capY tailY hTailOut hTailArrival hPeriod input height hPhase hEndTime hCells hUpper)
  refine ⟨α ⊕ Key D, inferInstance, right, ?_⟩
  rintro (p | p)
  · rw [hCapKey]
    exact Z.keys_side p
  · rw [hTailKey]
    exact ⟨_, rfl⟩

end ContinuousRectangleTilings.ActualDirectionalMoviePlan.Prepared
