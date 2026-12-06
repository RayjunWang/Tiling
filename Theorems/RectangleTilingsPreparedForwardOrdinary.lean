import Theorems.RectangleTilingsPreparedActualOutsideHalves
import Theorems.RectangleTilingsOwnedCausalOrdinaryHalves

/-! Execute the forward tagged schedule and feed its exact bank and array
history to the left collector. -/
set_option autoImplicit false
set_option maxHeartbeats 11500000
set_option maxRecDepth 16500
noncomputable section

namespace ContinuousRectangleTilings

open ProjectedArray ScheduledMovieRealization OutsideCellBatch StraightMovieBridge
open scoped Classical

namespace ProjectedArray.OutsideCellBatch.FixedBankCertificate

def withLanes {P : Finset (Box 4)} {M mesh : ℕ+} {movie : Fin 4}
    {start finish : ℤ} {C : LiteralMovieChronology start finish M} {A : HalfOpenLatticeBox 3}
    {τ κ : Type} {phase : Site 3} {I : Finset τ} {J : Finset κ} {O : κ → HalfOpenLatticeBox 3}
    {side gap gap' margin ports : ℕ} {k : Fin C.count}
    {L : PreselectedTransverseLanes mesh phase A I J O side gap margin}
    (L' : PreselectedTransverseLanes mesh phase A I J O side gap' margin) (hBox : L'.box = L.box)
    {address : Fin C.count × Fin ports ↪ τ} {D : OutsideCellBatch C movie A.finsetCells k}
    (X : FixedBankCertificate (P := P) L address D) : FixedBankCertificate (P := P) L' address D where
  count_le := X.count_le
  key_mem := X.key_mem
  parked_in_bank := by simpa only [hBox] using X.parked_in_bank
  parked_shape := X.parked_shape
  original_inside := X.original_inside
  original_avoids_bank := by simpa only [hBox] using X.original_avoids_bank
  original_pairwise := X.original_pairwise
  original_positive := X.original_positive
  parked_positive := X.parked_positive
  parked_phase := X.parked_phase
  true_charge := X.true_charge

end ProjectedArray.OutsideCellBatch.FixedBankCertificate

namespace ActualDirectionalMoviePlan.Prepared

variable {P : Finset (Box 4)} {M : ℕ+} {movie : Fin 4}
  {U : ActualDirectionalMovieStartup P M movie} {R : ActualDirectionalPlanRequests} {K B0 : ℕ}
  {L : ActualDirectionalMoviePlan U R K B0}
  {ι : Type} [DecidableEq ι] {A : HalfOpenLatticeBox 4} {I : Finset ι}
  {B : ι → HalfOpenLatticeBox 4} {kind : ι → DirectionalHoleKind movie} {top : ℕ}
  {S : ScheduledDirectionalMovie P A I B movie M kind U.floor.bottom top L.ScheduledLength
    (L.machine.schedule.gap K) K (L.machine.schedule.maxWidth K B0) (L.machine.schedule.expansion B0) U.early.oldSide U.early.oldCount}
  {W : ScheduledMovieRealization S} {phase : Site 3} {clearance size : ℕ}
  (V : L.Prepared W phase clearance size) (pack : InwardRunPackets (W := W) (L := L))

abbrev forwardPorts := (L.D.sizing R K).portsPerCell U.early K

def forwardAddress (F : S.ForwardEventChronology) : Fin F.timeline.count × Fin (forwardPorts (L := L)) ↪ L.BankKey where
  toFun p := .inl (p.1.castLE F.endpoint_count_le, p.2)
  inj' := by
    intro p q h
    have hPair := Sum.inl.inj h
    exact Prod.ext (Fin.ext (congrArg (fun t => t.1.val) hPair))
      (congrArg (fun t : Fin (ActualOutsideMovieScalars.eventSlots K) × Fin (forwardPorts (L := L)) => t.2) hPair)

abbrev forwardOwner (c : ↥S.forwardEvents) : Finset (Site 4) :=
  S.protectedRunSourceRegion S.towardCollector pack.source c.val

def ForwardOrdinaryCellBuilder (stock : PeriodicMovieClip M movie → Prop) : Prop :=
  ∀ (F : S.ForwardEventChronology),
    let C := F.timeline
    let base := (projectedLatticeBox A movie).finsetCells
    let cap := ArrayBoundary.empty P movie U.scale
    let physical := W.wrappedPhysical
    let batchGood (k : Fin C.count) (D : OutsideCellBatch C movie base k) :=
      Nonempty (OwnedBankCell (P := P) V.localBank (forwardAddress F) stock U.machine.terminalWidth L.machine.spatial.slack
        physical ((F.tag k.val).elim ∅ (forwardOwner pack)) D)
    let stateGood (k : ℕ) (held : ArrayBoundary P movie U.scale) :=
      Nonempty (CausalOrdinaryArrayState V.grid.room false L.ordinary.mesh L.ordinary.arrayGap
        (2 * K) L.D.ordinary.arrayBound cap k held)
    let valid (k : Fin C.count) (D : OutsideCellBatch C movie base k) (after : ArrayBoundary P movie U.scale) :=
      (F.tag k.val = none → D.count = 0) ∧ D.StrictAtRight ∧ batchGood k D ∧ stateGood (k.val + 1) after
    ∀ (D : ∀ k : Fin C.count, OutsideCellBatch C movie base k)
      (state : ℕ → ArrayBoundary P movie U.scale) (k : Fin C.count) (c : ↥S.forwardEvents),
      F.tag k.val = some c → state 0 = cap → stateGood k.val (state k.val) →
      (∀ j : Fin C.count, j.val < k.val → valid j (D j) (state (j.val + 1)) ∧
        CellPositive physical (priorFootprint D j.val) (D j) (state j.val) (state (j.val + 1))) →
      ∃ batch : OutsideCellBatch C movie base k, ∃ after : ArrayBoundary P movie U.scale,
        batch.StrictAtRight ∧ batchGood k batch ∧ stateGood (k.val + 1) after ∧
        CellPositive physical (priorFootprint D k.val) batch (state k.val) after

theorem producesLeft_of_forwardOrdinaryCells (hP : TwoAxisCondition P)
    (hM : ∀ T ∈ P, ∀ j, (T j : ℕ) ∣ (M : ℕ))
    (stock : PeriodicMovieClip M movie → Prop)
    (hStock : ∀ p, stock p → OutsidePortGeometry (projectedLatticeBox A movie) p U.cutoff U.machine.terminalWidth
      U.machine.phasePad U.machine.rawBound L.machine.budget.numerics.sourceGuard
      U.machine.rodMinimum U.machine.clearance U.machine.exteriorMinimum)
    (hMargin : U.machine.clearance ≤ L.machine.spatial.bankMargin)
    (retime : LeftOutsideRetiming P M movie V.center S.time.lo (max U.cutoff U.machine.terminalWidth))
    (build : V.ForwardOrdinaryCellBuilder pack stock) : Prepared.producesLeft L V pack := by
  have hLength : 0 < L.ScheduledLength := by
    change 0 < U.machine.fullMovieLength L.machine.clock.middle
    rw [← L.machine.scheduleClock]
    exact L.machine.schedule.length_pos
  have hPark : 0 < S.recodingHeight := by
    rw [V.recoding, RealizedMovieSizing.collar]
    exact Nat.mul_pos (Nat.zero_lt_one.trans_le (le_max_left _ _)) U.early.slot_pos
  obtain ⟨F⟩ := S.exists_forwardEventChronology hLength
  let cap := ArrayBoundary.empty P movie U.scale
  let owner := forwardOwner pack
  let address := forwardAddress F
  have hStart : EndpointArrayPlacement.BeforeCell V.grid.room false L.ordinary.arrayGap 0 cap := by
    refine ⟨EndpointArrayPlacement.empty V.grid.room false L.ordinary.arrayGap, ?_⟩
    intro p hp
    exact (Finset.notMem_empty _ hp).elim
  let start : CausalOrdinaryArrayState V.grid.room false L.ordinary.mesh L.ordinary.arrayGap
      (2 * K) L.D.ordinary.arrayBound cap 0 cap := CausalOrdinaryArrayState.start hStart
  obtain ⟨D, state, hInitial, hHistory⟩ := W.exists_ownedCausalForwardOrdinaryHalf V.localBank V.grid.room cap
    F address stock U.machine.terminalWidth L.machine.spatial.slack owner hLength hPark U.early.minimum B0 clearance
    V.geom V.separated V.charge (fun T hT => hM T hT movie) ⟨start⟩ (build F)
  let cert := fun k => ((hHistory k).1.2.2.1).some
  let bankCert := fun k => FixedBankCertificate.withLanes (L := V.localBank) V.bank rfl (cert k).bank
  have hEnd : CausalOrdinaryArrayState V.grid.room false L.ordinary.mesh L.ordinary.arrayGap
      (2 * K) L.D.ordinary.arrayBound cap F.timeline.count (state F.timeline.count) := by
    by_cases h : F.timeline.count = 0
    · rw [h, hInitial]
      exact start
    · let last : Fin F.timeline.count := ⟨F.timeline.count - 1, by omega⟩
      have hLast : last.val + 1 = F.timeline.count := by dsimp only [last]; omega
      exact hLast ▸ ((hHistory last).1.2.2.2).some
  have hArrays : F.timeline.count * (2 * K) * L.D.ordinary.arrayBound ≤ (L.D.sizing R K).arrayCount K := by
    have h := Nat.mul_le_mul_right L.D.ordinary.arrayBound (Nat.mul_le_mul_right (2 * K) F.endpoint_count_le)
    exact (by simpa only [ActualOutsideMovieScalars.eventSlots, ActualDirectionalCountedSources.sizing, Nat.mul_assoc] using h : _ ≤
      ActualOutsideMovieScalars.eventSlots K * (L.D.sizing R K).ordinaryArrays).trans
      (Nat.le_add_left _ _)
  have hSources : Fintype.card (Key D) ≤ (L.D.sizing R K).bankCount U.early K := by
    rw [← (L.D.sizing R K).bankCount_exact U.early K]
    exact Fintype.card_le_of_injective _ (FixedBankCertificate.familyKey bankCert).injective
  have hOwners : Finset.univ.biUnion (fun k : Fin F.timeline.count => (F.tag k.val).elim ∅ owner) = pack.forwardRegion := by
    ext u
    have h := Finset.ext_iff.mp (F.channelOwner_union owner) u
    simpa only [Finset.mem_biUnion, Finset.mem_univ, true_and, InwardRunPackets.forwardRegion, owner, forwardOwner] using h
  have hFinish : V.time.right.lower ≤ A.upper movie := by
    have h := V.center_right
    have he := S.rightHeight_end
    have hn : (0 : ℤ) ≤ (S.rightHeight : ℤ) := Int.natCast_nonneg _
    omega
  obtain ⟨left, hAddress, _⟩ := W.exists_actualLeftOutsideData_from_ownedCells V.bank V.center V.grid.room hP hM
    F D bankCert state hInitial hEnd L.ordinary_room_gap hArrays hSources (fun k => (hHistory k).2)
    pack.forwardRegion (fun k => (F.tag k.val).elim ∅ owner) (fun k => (cert k).ownership) hOwners
    (fun p => hStock _ ((cert p.1).originalStock p.2)) (fun p => (cert p.1).parkedArrival p.2)
    (fun p => ⟨((cert p.1).parkedWidth p.2).1, ((cert p.1).parkedWidth p.2).2.le.trans U.raw_terminal⟩)
    V.center_count V.center_left V.center_left_phase hFinish
    (fun p k hk => ((cert p.1).parkedWidth p.2).2.le.trans ((le_max_right _ _).trans (V.center_width k hk)))
    hMargin U.bottom_period V.bootstrap retime
  refine ⟨Key D, inferInstance, left, fun p => ?_⟩
  rw [hAddress]
  exact ⟨_, rfl⟩

end ActualDirectionalMoviePlan.Prepared
end ContinuousRectangleTilings
