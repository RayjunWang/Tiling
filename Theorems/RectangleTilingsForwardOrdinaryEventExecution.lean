import Theorems.RectangleTilingsPreparedOrdinaryBirth
import Theorems.RectangleTilingsPreparedOrdinaryParking
import Theorems.RectangleTilingsActualOrdinaryMasksFromStock
import Theorems.RectangleTilingsOrdinaryRecodingPhysicalReadback

/-! Execute an ordinary forward cell with its actual finite prefix.
The only choices are the positive atlas and local geometric compilers. -/
set_option autoImplicit false
set_option maxHeartbeats 30000000
set_option maxRecDepth 24500
noncomputable section

namespace ContinuousRectangleTilings.ActualDirectionalMoviePlan.Prepared

open ProjectedArray LiteralCohortTags ScheduledMovieRealization OutsideCellBatch
open scoped Classical

variable {P : Finset (Box 4)} {M : ℕ+} {movie : Fin 4}
  {U : ActualDirectionalMovieStartup P M movie} {R : ActualDirectionalPlanRequests} {K B0 : ℕ}
  {L : ActualDirectionalMoviePlan U R K B0}
  {ι : Type} [DecidableEq ι] {A : HalfOpenLatticeBox 4} {I : Finset ι}
  {B : ι → HalfOpenLatticeBox 4} {kind : ι → DirectionalHoleKind movie} {top : ℕ}
  {S : ScheduledDirectionalMovie P A I B movie M kind U.floor.bottom top L.ScheduledLength
    (L.machine.schedule.gap K) K (L.machine.schedule.maxWidth K B0) (L.machine.schedule.expansion B0) U.early.oldSide U.early.oldCount}
  {W : ScheduledMovieRealization S} {phase : Site 3} {clearance size : ℕ}
  (V : L.Prepared W phase clearance size)

def CompilesForwardAtlases : Prop :=
  ∀ {k : ℕ} (held : ArrayBoundary P movie U.scale)
    (H : CausalOrdinaryArrayState V.grid.room false L.ordinary.mesh L.ordinary.arrayGap
      (2 * K) L.D.ordinary.arrayBound (ArrayBoundary.empty P movie U.scale) k held)
    {prior : Finset (Site 3)}
    (X : PriorBankStock V.localBank L.machine.spatial.slack
      (L.sourceStock U.bankMinimum (projectedLatticeBox A movie)) prior), Nonempty (V.ForwardPrefixAtlases H X)

theorem exists_forwardOrdinaryCellBuilder_four {P : Finset (Box 4)} (hP : TwoAxisCondition P) (movie : Fin 4) :
    ∃ registryMinimum : ℕ, 0 < registryMinimum ∧
    registryMinimum = (exists_actualOrdinaryBirth_of_atlases_four hP movie).choose ∧
    ∀ (M : ℕ+) (hM : ∀ T ∈ P, ∀ j, (T j : ℕ) ∣ (M : ℕ))
      {U : ActualDirectionalMovieStartup P M movie} {R : ActualDirectionalPlanRequests} {K B0 : ℕ}
      (L : ActualDirectionalMoviePlan U R K B0)
      {ι : Type} [DecidableEq ι] {A : HalfOpenLatticeBox 4} {I : Finset ι}
      {B : ι → HalfOpenLatticeBox 4} {kind : ι → DirectionalHoleKind movie} {top : ℕ}
      {S : ScheduledDirectionalMovie P A I B movie M kind U.floor.bottom top L.ScheduledLength
        (L.machine.schedule.gap K) K (L.machine.schedule.maxWidth K B0) (L.machine.schedule.expansion B0) U.early.oldSide U.early.oldCount}
      {W : ScheduledMovieRealization S} {phase : Site 3} {clearance size : ℕ}
      (V : L.Prepared W phase clearance size) (pack : InwardRunPackets (W := W) (L := L)),
    registryMinimum = U.registryMinimum → V.CompilesForwardAtlases →
    (∀ X : StraightMovieBridge M movie, (∀ j, j ≠ X.outgoing.normal →
      (U.bridgeMinimum : ℤ) ≤ X.outgoing.footprint.upper j - X.outgoing.footprint.lower j) → FiniteRegionTiling P X.cells) →
    U.cap.minimumPort ≤ U.machine.terminalWidth → L.cap.nativeGuard ≤ L.ordinary.arrayGap →
    V.ForwardOrdinaryCellBuilder pack (L.sourceStock U.bankMinimum (projectedLatticeBox A movie)) := by
  let select := exists_actualOrdinaryBirth_of_atlases_four hP movie
  let registryMinimum := select.choose
  have makeBirth := select.choose_spec.2.2
  refine ⟨registryMinimum, select.choose_spec.1, rfl, ?_⟩
  intro M hM U R K B0 L ι _ A I B kind top S W phase clearance size V pack hRegistry makeAtlas bridge hMinPort hArrayGuard
  intro F C base cap physical batchGood stateGood valid D state k c hTag hInitial hState hHistory
  let H := hState.some
  let address := forwardAddress F
  let owner (i : Fin C.count) := (F.tag i.val).elim ∅ (forwardOwner pack)
  have history (j : Fin C.count) (hj : j.val < k.val) := (hHistory j hj).1.2.2.1
  let prior := priorFootprint D k.val
  let X := PriorBankStock.of_ordinaryPrefix (L := V.localBank) (address := address) D k.val owner history
  obtain ⟨atlas⟩ := makeAtlas (state k.val) H X
  let event : Fin (ActualOutsideMovieScalars.eventSlots K) := k.castLE F.endpoint_count_le
  have hc : c.val ∈ S.clusters := (Finset.mem_filter.mp c.property).1
  have hDir : S.towardCollector c.val = true := (Finset.mem_filter.mp c.property).2
  have hClock : C.cell k.val = (S.eventParkingSpan c.val).movieOriented (S.towardCollector c.val) := by
    rw [hDir, EventInterval.movieOriented, if_pos rfl]
    exact (F.tag_read k.val k.isLt c).mp hTag
  have hLength : 0 < L.ScheduledLength := by
    change 0 < U.machine.fullMovieLength L.machine.clock.middle
    rw [← L.machine.scheduleClock]
    exact L.machine.schedule.length_pos
  have hPark : 0 < S.recodingHeight := by
    rw [V.recoding, RealizedMovieSizing.collar]
    exact Nat.mul_pos (Nat.zero_lt_one.trans_le (le_max_left _ _)) U.early.slot_pos
  have hShort : L.machine.schedule.maxWidth K B0 + U.floor.bottom + top ≤ clearance := by
    have h := L.registry_clearance.trans V.clear
    have ht := V.top_lt.le
    unfold OrdinaryLateScalars.registryPhysicalClearance at h
    dsimp only at h
    omega
  have hAtlasCount : Fintype.card H.catalogue.Slot ≤
      (L.D.sizing R K).arrayCount K + ActualOutsideMovieScalars.eventSlots K * (2 * K) := by
    have hK : k.val ≤ ActualOutsideMovieScalars.eventSlots K := k.isLt.le.trans F.endpoint_count_le
    exact (H.slots.trans (Nat.mul_le_mul_right (2 * K) hK)).trans (Nat.le_add_left _ _)
  obtain ⟨boxes, born, hBoxStored, hBoxBank, hClearBank, hClearHeld, hClearRun⟩ :=
    makeBirth M hM L V c.val hc false event (state k.val) (Finset.univ : Finset X.Key) X.parked
      (V.ForwardHeldActual H) (fun _ => 0) atlas.occupied (V.forwardPriorAddress X) atlas.stored atlas.bank
      (fun p j => by rw [atlas.stored_box]; exact ⟨(V.grid.roomNested (H.catalogue.owner p) j).1.trans (H.catalogue.nested p j).1, (H.catalogue.nested p j).2.1, (H.catalogue.nested p j).2.2.trans (V.grid.roomNested (H.catalogue.owner p) j).2.2⟩)
      (fun p => congrFun atlas.bank_box p) atlas.held_read (atlas.prior_read.trans X.cover.symm)
      (fun p _ => atlas.at_address p) (V.forwardPriorAddress_injective X).injOn hAtlasCount hRegistry
      L.registry_reserve_gap L.registry_bank_gap
  have hReserve (r : PhysicalRunIndex I kind) : (W.packet r).reserve = (pack.source r).packet.reserve := by rw [pack.packet_eq r]
  obtain ⟨N, clock, hHeight, hPhysical, hRunRead, hRunNative, hRunBank⟩ :=
    W.exists_inwardRunEventInputs pack.source V.runSidePositive U.machine.rawBound pack.width pack.packet_eq c.val hc V.localBank
      hLength hPark U.early.bottom_lt (V.top_lt.trans_le U.early.top_le) V.geom V.separated V.charge
      (V.padding.symm ▸ U.raw_event_pad) hShort (show L.cap.sourceGap + W.expansion ≤ clearance from
        (V.expansion.trans L.expansion_eq).symm ▸ L.cap_run_native_clear.trans V.clear)
      C k hClock ∅ (Finset.empty_subset _)
  have hExtrude (z : ℤ) (n : ℕ) : extrudedRegion movie z n ∅ = ∅ := by simp [extrudedRegion]
  simp only [hDir, EventInterval.movieOriented, if_true, hExtrude, Finset.union_empty] at clock hHeight hPhysical hRunRead
  obtain ⟨hDis, hPorts, geometry⟩ := V.exists_ordinarySourceBatch pack born hDir hClearRun
    ((max_le U.bank_period (max_le U.cap_rod_period U.machine_rod_period)).trans U.ordinary_period_width)
    ((max_le U.bank_source_guard (max_le U.cap_clearance U.machine_clearance)).trans L.early_guard_buffer)
    (((le_max_right _ _).trans U.cap_guard).trans (((le_max_right _ _).trans U.source_guard).trans L.early_guard_station))
    hShort (by rw [L.expansion_eq]; simpa only [two_mul, Nat.add_assoc] using L.cap_run_pair_clear.trans V.clear)
  let rawRun := V.ordinaryRunBatch pack c.val
  let run := rawRun.castFaceDirection (by rw [hDir]) hDir
  let ext := born.sources.weakenBounds U.raw_ordinary (show _ ≤ _ from le_rfl)
  let T := ext.append run hDis
  let nb (p : ι) := projectedLatticeBox (B p) movie
  let native := N.active.biUnion (fun p => (nb p).finsetCells)
  let released := W.eventRunStationary c.val
  have hClip (p : Fin run.count) : run.orientedParkingClip p = rawRun.orientedParkingClip p :=
    rawRun.castFaceDirection_orientedClip _ _ p
  have hChoose : ∀ (p : Fin T.count),
      (∃ q : Fin born.sources.count, T.orientedParkingClip p = born.sources.orientedParkingClip q) ∨
      (∃ q : Fin rawRun.count, T.orientedParkingClip p = rawRun.orientedParkingClip q) := by
    intro p
    have h := ext.append_orientedClip run hDis p
    cases he : ext.appendIndex run hDis p with
    | inl q => exact Or.inl ⟨q, by simpa only [T, he, Sum.elim_inl, ext, LiteralMoviePorts.weakenBounds_orientedClip] using h⟩
    | inr q => exact Or.inr ⟨q, (by simpa only [T, he, Sum.elim_inr] using h : _ = run.orientedParkingClip q).trans (hClip q)⟩
  have hNativeSource (p : Fin born.sources.count) (q : ι) (hq : q ∈ N.active) :
      (born.sources.orientedParkingClip p).footprint.SeparatedBy (nb q) (L.stationGuard : ℤ) := by
    have hActive := S.recodingActive_subset_eventExitColumns c.val hc hPark N (S.band c.val) (S.band_bounds c.val hc).2.1
      (by simp [hDir, ScheduledDirectionalMovie.recodingEmitFace]) hq
    exact born.sourceExit p q (by simpa only [hDir, if_true] using hActive)
  have hPriorBox (q : X.Key) : (X.parked q).footprint.IsNestedIn (atlas.bank.box (V.forwardPriorAddress X q)) := by
    rw [atlas.bank_box]
    exact X.nested q
  have hBirthBank (p : Fin born.sources.count) (q : L.BankKey) (n : Fin 3) :
      Disjoint (V.localBank.box (q, n)).finsetCells (born.sources.orientedParkingClip p).footprint.finsetCells := by
    let slot : ForwardBankSlot (L := L) := ⟨(q,n), Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩⟩
    simpa only [atlas.bank_box] using ((hClearBank p slot).disjoint_finsetCells (Int.natCast_nonneg _)).symm
  have hOldSlot (p : ArrayCarrier P) (hp : p ∈ (state k.val).carriers) : ∃ z : H.catalogue.Slot,
      (arrayFootprint movie ((state k.val).atom p) U.scale).IsNestedIn (atlas.stored.box z) := by
    rw [H.split] at hp
    have hp' : p ∈ H.ordinary.carriers := by simpa [cap, ArrayBoundary.empty] using hp
    rw [H.catalogue.covers] at hp'
    obtain ⟨z, _, hz⟩ := Finset.mem_biUnion.mp hp'
    refine ⟨z, fun j => ?_⟩
    rw [atlas.stored_box]
    have h := H.catalogue.clear z p hz j
    change _ ≤ (arrayFootprint movie ((H.catalogue.template z).atom p) U.scale).lower j ∧ _ ∧
      (arrayFootprint movie ((H.catalogue.template z).atom p) U.scale).upper j ≤ _
    exact ⟨by have hx := h.1; omega, arrayFootprint_ordered _ _ _ j, by have hx := h.2; omega⟩
  have hBirthHeld (p : Fin born.sources.count) (q : ArrayCarrier P) (hq : q ∈ (state k.val).carriers) :
      (born.sources.orientedParkingClip p).footprint.SeparatedBy (arrayFootprint movie ((state k.val).atom q) U.scale)
        (L.stationGuard : ℤ) := by
    obtain ⟨z, hn⟩ := hOldSlot q hq
    exact ((hClearHeld p z).symm.mono_endpoints (fun j => ⟨(hn j).1, (hn j).2.2⟩)).symm
  have hHeldMachine : (state k.val).footprintSupport ⊆ V.grid.machine.finsetCells := by
    rw [← atlas.held_read]
    intro x hx
    obtain ⟨z, _, hz⟩ := Finset.mem_biUnion.mp hx
    have hz' := (atlas.stored.contains z) hz
    exact (V.grid.roomNested (H.catalogue.owner z)).finsetCells_subset
      ((H.catalogue.nested z).finsetCells_subset (by simpa only [atlas.stored_box] using hz'))
  have hPriorApart : Disjoint prior (state k.val).footprintSupport := by
    refine Finset.disjoint_left.mpr (fun x hx hh => ?_)
    change x ∈ priorFootprint D k.val at hx
    obtain ⟨q, _, hq⟩ := Finset.mem_biUnion.mp (X.cover.symm ▸ hx)
    exact Finset.disjoint_left.mp ((W.bankFootprint_separated_machine V.localBank (X.key_mem q)
      (X.parked q).footprint (X.nested q)).disjoint_finsetCells (Int.natCast_nonneg _)) (hHeldMachine hh) hq
  have hPriorRun : Disjoint prior released := by
    refine Finset.disjoint_left.mpr (fun x hx hh => ?_)
    change x ∈ priorFootprint D k.val at hx
    obtain ⟨q, _, hq⟩ := Finset.mem_biUnion.mp (X.cover.symm ▸ hx)
    exact Finset.disjoint_left.mp (W.eventRunStationary_avoids_bank V.localBank c.val (X.key_mem q)
      (X.parked q).footprint (X.nested q)) hh hq
  have hRunComplement : released ⊆ (projectedLatticeBox A movie).finsetCells \ (native ∪ prior) := by
    simpa only [Finset.union_empty] using W.releasedRunFootprint_complement (static := ∅)
      (W.recoding_seam_physical_readback c.val hc hPark N).2 hPriorRun (by simp)
  have hSourceNative (p : Fin T.count) (q : ι) (hq : q ∈ N.active) :
      (T.orientedParkingClip p).footprint.SeparatedBy (nb q) (L.cap.sourceGap : ℤ) := by
    rcases hChoose p with ⟨r, hr⟩ | ⟨r, hr⟩
    · exact hr.symm ▸ (hNativeSource r q hq).lower_gap (Int.ofNat_le.mpr L.ordinary_cap_source_gap)
    · exact hr.symm ▸ hRunNative r q hq
  have hSourceBank (p : Fin T.count) (q : L.BankKey) (hq : q ∈ (Finset.univ : Finset L.BankKey)) (n : Fin 3) :
      Disjoint (V.localBank.box (q, n)).finsetCells (T.orientedParkingClip p).footprint.finsetCells := by
    rcases hChoose p with ⟨r, hr⟩ | ⟨r, hr⟩
    · exact hr.symm ▸ hBirthBank r q n
    · exact hr.symm ▸ hRunBank r q hq n
  have hSourceFixed (p : Fin T.count) (q : X.Key) :
      (T.orientedParkingClip p).footprint.SeparatedBy (X.parked q).footprint (L.cap.sourceGap : ℤ) := by
    rcases hChoose p with ⟨r, hr⟩ | ⟨r, hr⟩
    · exact hr.symm ▸ (((hClearBank r (V.forwardPriorAddress X q)).symm.mono_endpoints
        (fun j => ⟨(hPriorBox q j).1, (hPriorBox q j).2.2⟩)).symm).lower_gap (Int.ofNat_le.mpr L.ordinary_cap_source_gap)
    · exact hr.symm ▸ (S.protectedRunBatch_parkedClearance S.towardCollector pack.source V.runSidePositive
        U.machine.rawBound pack.width (runReserveApart pack) c.val W hReserve V.localBank r (X.address q) (X.key_mem q)
        (X.parked q).normal (X.parked q).footprint (X.nested q)).lower_gap (Int.ofNat_le.mpr L.cap_local_gap)
  have hPaddedHeld (p : Fin T.count) (q : ArrayCarrier P) (hq : q ∈ (state k.val).carriers ∪ born.born.carriers) :
      (T.orientedParkingClip p).footprint.SeparatedBy (arrayFootprint movie ((state k.val).atom q) U.scale)
        (L.cap.sourceGap : ℤ) := by
    rcases hChoose p with ⟨r, hr⟩ | ⟨r, hr⟩
    · rw [hr]
      rcases Finset.mem_union.mp hq with hq | hq
      · exact (hBirthHeld r q hq).lower_gap (Int.ofNat_le.mpr L.ordinary_cap_source_gap)
      · exact (born.sourceBorn r q hq).lower_gap (Int.ofNat_le.mpr L.ordinary_cap_source_gap)
    · rw [hr]
      obtain ⟨f, hn⟩ : ∃ t, (arrayFootprint movie ((state k.val).atom q) U.scale).IsNestedIn (V.grid.room t) := by
        rcases Finset.mem_union.mp hq with hq | hq
        · obtain ⟨J, _⟩ := H.placement
          exact ⟨J.tag q, J.nested q hq⟩
        · obtain ⟨J, _⟩ := born.exists_birthPlacement clock.birth_period
          exact ⟨J.tag q, J.nested q hq⟩
      exact (S.protectedRunBatch_heldClearance S.towardCollector pack.source V.runSidePositive U.machine.rawBound
        pack.width (runReserveApart pack) c.val W hReserve V.grid r f _ hn).lower_gap
        (Int.ofNat_le.mpr (L.capGapSpace.trans (by have hh := L.cap_space_reserve; omega)))
  have hPair : Pairwise fun p q : Fin T.count =>
      Disjoint (T.orientedParkingClip p).footprint.finsetCells (T.orientedParkingClip q).footprint.finsetCells :=
    fun _ _ hn => (geometry.pair hn).disjoint_finsetCells (Int.natCast_nonneg _)
  have hNativeDis (p : Fin T.count) : Disjoint (T.orientedParkingClip p).footprint.finsetCells native := by
    exact Finset.disjoint_left.mpr fun _ hx hy => by
      obtain ⟨q, hq, hy⟩ := Finset.mem_biUnion.mp hy
      exact Finset.disjoint_left.mp ((hSourceNative p q hq).disjoint_finsetCells (Int.natCast_nonneg _)) hx hy
  have hExtApart (p : Fin born.sources.count) : Disjoint (born.sources.orientedParkingClip p).footprint.finsetCells
      ((native ∪ prior) ∪ released) := by
    rw [Finset.disjoint_union_right, Finset.disjoint_union_right]
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · exact Finset.disjoint_left.mpr fun _ hx hy => by
        obtain ⟨q, hq, hy⟩ := Finset.mem_biUnion.mp hy
        exact Finset.disjoint_left.mp ((hNativeSource p q hq).disjoint_finsetCells (Int.natCast_nonneg _)) hx hy
    · change Disjoint _ (priorFootprint D k.val)
      exact Finset.disjoint_left.mpr fun _ hx hy => by
        obtain ⟨q, _, hy⟩ := Finset.mem_biUnion.mp (X.cover.symm ▸ hy)
        exact Finset.disjoint_left.mp (hBirthBank p (X.address q) (X.parked q).normal).symm hx ((X.nested q).finsetCells_subset hy)
    · dsimp only [released]
      rw [← W.eventAssignedRuns_masks c.val]
      exact Finset.disjoint_left.mpr fun _ hx hy => by
        obtain ⟨q, _, hy⟩ := Finset.mem_biUnion.mp hy
        exact Finset.disjoint_left.mp ((hClearRun p q).disjoint_finsetCells (Int.natCast_nonneg _)) hx hy
  have hMask := W.inward_birthMask_avoids_held V.grid born.sources (S.band c.val) W.wrappedPhysical
    (state k.val).footprintSupport prior ∅ hHeldMachine hPriorApart (by simp)
    (fun p => Finset.disjoint_left.mpr fun _ hx hy => by
      obtain ⟨q, hq, hy⟩ := Finset.mem_biUnion.mp hy
      exact Finset.disjoint_left.mp ((hBirthHeld p q hq).disjoint_finsetCells (Int.natCast_nonneg _)) hx hy)
    (by rw [hExtrude, Finset.union_empty] <;> rfl)
  have hFresh (p : Fin T.count) (q : X.Key) : X.address q ≠ address (k, p.castLE hPorts) :=
    FixedBankCertificate.prefixKey_before D k.val (fun j hj => (history j hj).some.bank) k rfl q _
  have hStocks : T.count + Fintype.card X.Key ≤ (L.D.sizing R K).bankCount U.early K := by
    have h := X.key_card_plus_current
      (⟨fun p : Fin T.count => address (k, p.castLE hPorts), fun p q he =>
        Fin.ext (congrArg (fun a => a.2.val) (address.injective he))⟩) (fun _ => Finset.mem_univ _) (fun q p => hFresh p q)
    simpa only [Finset.card_univ, Fintype.card_fin, Nat.add_comm, (L.D.sizing R K).bankCount_exact U.early K] using h
  have hRoom (j : Fin 3) : (L.cap.positiveRoom : ℤ) ≤
      (projectedLatticeBox A movie).upper j - (projectedLatticeBox A movie).lower j := by
    have h := (L.cap.ambientFloor_bounds U.cap L.D.capCoarse).1.trans
      ((L.cap.ambientFloorWithFar_bounds U.cap L.D.capCoarse L.far B0 L.capWidth L.runExpansion).1.trans
        (L.cap_ambient.trans (L.machine.scheduleAmbient.trans V.size_le)))
    exact (Int.ofNat_le.mpr h).trans (V.ambient (movie.succAbove j))
  have hPlacement : ∀ store : ArrayBoundary P movie U.scale, store.carriers = (state k.val).carriers ∪ born.born.carriers →
      store.carriers.card ≤ (L.D.sizing R K).arrayCount K + R.extraCapNative ∧
      ∃ tag : ArrayCarrier P → MovieEndpointTag M (ActualOutsideMovieScalars.eventSlots K),
        (∀ p ∈ store.carriers, (arrayFootprint movie (store.atom p) U.scale).IsNestedIn (V.grid.room (tag p))) ∧
        ((store.carriers : Set (ArrayCarrier P)).Pairwise fun p q => tag p = tag q →
          (arrayFootprint movie (store.atom p) U.scale).SeparatedBy (arrayFootprint movie (store.atom q) U.scale)
            (L.ordinary.arrayGap : ℤ)) := by
    intro store hStore
    obtain ⟨old, hOld⟩ := H.placement
    obtain ⟨now, hNow⟩ := born.exists_birthPlacement clock.birth_period
    have hCountBorn : born.born.carriers.card ≤ (2 * K) * L.D.ordinary.arrayBound := by
      rw [born.catalogue.covers]
      calc
        _ ≤ (Finset.univ : Finset born.catalogue.Slot).card * L.D.ordinary.arrayBound := by
          apply Finset.card_biUnion_le_card_mul
          exact fun z _ => born.local_count z
        _ ≤ _ := by
          rw [Finset.card_univ]
          exact Nat.mul_le_mul_right _ (born.cut_count.trans (by rw [L.ordinaryCount]))
    have hCountOld := H.total_count
    have hBoth : store.carriers.card ≤ (k.val + 1) * ((2 * K) * L.D.ordinary.arrayBound) := by
      rw [hStore, Nat.add_mul, Nat.one_mul]
      exact (Finset.card_union_le _ _).trans (Nat.add_le_add
        (by simpa only [cap, ArrayBoundary.empty, Finset.card_empty, Nat.zero_add, Nat.mul_assoc] using hCountOld) hCountBorn)
    have hCount : store.carriers.card ≤ (L.D.sizing R K).arrayCount K :=
      (hBoth.trans (Nat.mul_le_mul_right _ (k.isLt.trans_le F.endpoint_count_le))).trans (Nat.le_add_left _ _)
    exact ⟨hCount.trans (Nat.le_add_right _ _), old.exists_storeTags now hStore (fun p hp q hq he =>
      (Nat.lt_irrefl k.val) (hOld p hp event (he.trans (hNow q hq))))⟩
  have hStock : ∀ p, L.sourceStock U.bankMinimum (projectedLatticeBox A movie) (T.orientedParkingClip p) := by
    intro p
    apply L.sourceStock_of_unaryBatch geometry (max_le U.terminal_cutoff le_rfl)
      (U.cap_clear_normal.trans ((le_max_left _ _).trans (le_max_right _ _))) _ p
    intro q
    let X := T.orientedParkingClip q
    have hp : 0 < X.normalLength := by
      have hm : 0 < stockRodMinimum U U.bankMinimum :=
        U.cap_rod_pos.trans_le ((le_max_left _ _).trans (le_max_right _ _))
      have hw := (Int.natCast_pos.mpr hm).trans_le ((geometry.rod q).minWidth X.normal)
      apply Int.natCast_pos.mp
      simpa only [X.normalLength_cast, PeriodicMovieClip.normalStart] using hw
    have hPer := X.normalLength_dvd
    have hw := Int.ofNat_le.mpr (U.exterior_period.trans (Nat.le_of_dvd hp hPer))
    simpa only [X.normalLength_cast, PeriodicMovieClip.normalStart] using hw
  have hSelection (hSome : 0 < T.count) := V.exists_literalOrdinaryParking hM address k T hPorts clock N X
    (state k.val) born.born bridge hSome hHeight
    (by simpa only [T, if_true] using clock.birth_end.symm) hSourceBank
    (fun _ X hn => W.bankBridge_avoids_actualPhysical V.localBank (Finset.mem_univ _) X hn false)
    geometry hStocks hFresh rfl hSourceNative hSourceFixed hPaddedHeld
    L.bank_stock_margin hMinPort (L.capNativeGap.trans L.cap_placement_gap) hArrayGuard hRoom hPlacement
  have hRoomPair : Pairwise fun a b => (V.grid.room a).SeparatedBy (V.grid.room b) 1 := by
    have h := (L.capNativeGuard.trans_le (L.capNativeGap.trans L.cap_placement_gap))
    exact fun _ _ hn => (V.grid.roomPair hn).lower_gap (by exact_mod_cast h)
  obtain ⟨batch, next, hStrict, hBank, hNext, hPos⟩ := born.compile_owned_cell_and_state (static := ∅) V.localBank address k H U.raw_ordinary
    run hDis hPorts clock rfl (by rw [L.ordinaryCount]) le_rfl hP hM (U.cutoff_pos.trans_le U.terminal_cutoff)
    U.scale_pos hRoomPair X.subset_base hRunComplement (W.eventRun_release_positive hP hM c.val hc)
    (hHeldMachine.trans V.grid.nested.finsetCells_subset) (L.sourceStock U.bankMinimum (projectedLatticeBox A movie))
    hStock born.portsDisjointPhysical hExtApart (fun p => (hClip p).symm ▸ (hRunRead p).1)
    (fun p => (hClip p).symm ▸ (hRunRead p).2.1) (fun p => (hClip p).symm ▸ (hRunRead p).2.2)
    hPair hNativeDis hSourceBank hSelection
    (by simpa only [Finset.union_empty] using congrArg (fun F => (state k.val).footprintSupport ∪ F) X.cover)
    (by rw [hExtrude, Finset.union_empty] <;> rfl) hMask
  exact ⟨batch, next, hStrict, by simpa only [batchGood, physical, hTag, Option.elim_some, forwardOwner] using hBank, hNext, hPos⟩

end ContinuousRectangleTilings.ActualDirectionalMoviePlan.Prepared
