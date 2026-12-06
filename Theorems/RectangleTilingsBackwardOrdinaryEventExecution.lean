import Theorems.RectangleTilingsActualForwardOrdinaryHalf
import Theorems.RectangleTilingsPreparedRightHeldAtlas
import Theorems.RectangleTilingsPreparedRightStationaryWorld

/-! Execute a backward ordinary cell against the cap prefix and the exact
already occupied ordinary slots. -/
set_option autoImplicit false
set_option maxHeartbeats 42000000
set_option maxRecDepth 24500
noncomputable section

namespace ContinuousRectangleTilings.ActualDirectionalMoviePlan.Prepared

open ProjectedArray LiteralCohortTags ScheduledMovieRealization OutsideCellBatch
open scoped Classical

variable {P : Finset (Box 4)} {M : ℕ+} {movie : Fin 4}
  {U : ActualDirectionalMovieStartup P M movie} {K B0 : ℕ}
  {solver : ActualDirectionalHeldSolvers P M movie U.scale} {L : ActualDirectionalMoviePlan U solver.requests K B0}
  {ι : Type} [DecidableEq ι] {A : HalfOpenLatticeBox 4} {I : Finset ι}
  {B : ι → HalfOpenLatticeBox 4} {kind : ι → DirectionalHoleKind movie} {top : ℕ}
  {S : ScheduledDirectionalMovie P A I B movie M kind U.floor.bottom top L.ScheduledLength
    (L.machine.schedule.gap K) K (L.machine.schedule.maxWidth K B0) (L.machine.schedule.expansion B0) U.early.oldSide U.early.oldCount}
  {W : ScheduledMovieRealization S} {clearance size : ℕ}
  {V : L.Prepared W 0 clearance size} {pack : InwardRunPackets (W := W) (L := L)}
  {F : S.BackwardEventChronology} {n : ℕ} {hn : n ≤ F.timeline.count} {α : Type} [Fintype α]
  (Z : V.RightCapProgram pack F n hn α)

theorem backwardOrdinaryCellBuilder_of_actualStock (hP : TwoAxisCondition P)
    (hM : ∀ T ∈ P, ∀ j, (T j : ℕ) ∣ (M : ℕ))
    (hRegistry : U.registryMinimum = (exists_actualOrdinaryBirth_of_atlases_four hP movie).choose)
    (hBankEq : U.bankMinimum = (PriorBankStock.exists_uniform_ordinaryAtlas_from_prior_three hP movie).choose)
    (bridge : ∀ X : StraightMovieBridge M movie, (∀ j, j ≠ X.outgoing.normal →
      (U.bridgeMinimum : ℤ) ≤ X.outgoing.footprint.upper j - X.outgoing.footprint.lower j) → FiniteRegionTiling P X.cells) :
    BackwardOrdinaryCellBuilder Z := by
  intro D state k c hTag hInitial hState hHistory
  let C := F.timeline.drop n hn
  let physical := reflectRegion movie 0 W.wrappedPhysical ∪ Z.world
  let tag (k : ℕ) := F.tag (n + k)
  let H := hState.some
  let address := backwardTailAddress F n hn
  let owner (i : Fin C.count) := (tag i.val).elim ∅ (fun c => reflectRegion movie 0 (backwardOwner pack c))
  have history (j : Fin C.count) (hj : j.val < k.val) := (hHistory j hj).1.2.2.1
  let prior := priorFootprint D k.val
  let X₀ := PriorBankStock.of_ordinaryPrefix (L := V.localBank) (address := address) D k.val owner history
  have hStockApart (p : Z.bank_stock.Key) (q : X₀.Key) : Z.bank_stock.address p ≠ X₀.address q := Z.bank_stock_apart p _
  let X := Z.bank_stock.append X₀ hStockApart
  let event : Fin (ActualOutsideMovieScalars.eventSlots K) := (F.originalIndex n hn k).castLE F.endpoint_count_le
  have hc : c.val ∈ S.clusters := (Finset.mem_filter.mp c.property).1
  have hDir : S.towardCollector c.val = false := (Finset.mem_filter.mp c.property).2
  have hRef (J : EventInterval) : J.movieOriented false = J.reflectTime 0 := by
    cases J
    simp [EventInterval.movieOriented, EventInterval.reflectTime]
  have hClock : C.cell k.val = (S.eventParkingSpan c.val).movieOriented (S.towardCollector c.val) := by
    rw [F.timeline.drop_cell n hn k.val k.isLt, hDir, hRef]
    exact (F.tag_read (n + k.val) (F.originalIndex n hn k).isLt c).mp hTag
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
  obtain ⟨storedAtlas, hStoredMachine, hStoredRead, hStoredAtom⟩ := exists_rightHeldAtlas Z H
  have hAtlasCount : Fintype.card (↥Z.cap.carriers ⊕ H.catalogue.Slot) ≤
      (L.D.sizing solver.requests K).arrayCount K + ActualOutsideMovieScalars.eventSlots K * (2 * K) := by
    have hK : n + k.val ≤ ActualOutsideMovieScalars.eventSlots K := (F.originalIndex n hn k).isLt.le.trans F.endpoint_count_le
    rw [Fintype.card_sum, Fintype.card_coe]
    exact Nat.add_le_add (Z.cap_count.trans (by
      exact (le_max_right _ _).trans (Nat.le_add_right _ _))) (H.slots.trans (Nat.mul_le_mul_right (2 * K) hK))
  let makeBank := (PriorBankStock.exists_uniform_ordinaryAtlas_from_prior_three hP movie).choose_spec.2
  let localBase := projectedLatticeBox A movie
  have hBankBounds := ActualMachineGridBankScalars.choose_bank_bounds M L.bankMesh U.machine L.machine.collars L.rooms B0
    L.machine.width L.machine.depth L.machine.exteriorFat L.machine.exteriorClearance L.machine.budget.numerics.sourceGuard
    L.machine.budget.numerics.ambientMinimum
  rw [← L.machine.spatial_eq] at hBankBounds
  have hBankPeriod := (L.ordinary.hMeshM.trans L.bank_period_ordinary).trans hBankBounds.1
  have hBankWidth (j : Fin 3) : (U.bankMinimum : ℤ) ≤ localBase.upper j - localBase.lower j :=
    (Int.ofNat_le.mpr (L.bank_minimum_ambient.trans (L.machine.scheduleAmbient.trans V.size_le))).trans
      (V.ambient (movie.succAbove j))
  have hMargin : 0 < L.machine.spatial.bankMargin := by have h := L.cap_bank_margin; omega
  obtain ⟨occupied, hEach, hOccupied, hUnion, bankAtlas, hBank⟩ := makeBank M hM V.localBank L.machine.spatial.slack
    (L.sourceStock U.bankMinimum localBase) (Z.lanes ∪ prior) X L.ordinary.mesh L.ordinary.chartFat
    (stockRodMinimum U U.bankMinimum) U.machine.rawBound (stockRodClearance U U.bankMinimum)
    L.bank_period_ordinary (fun _ => Int.ModEq.refl _)
    (by simpa only [← hBankEq] using L.bank_minimum_side) (by simpa only [← hBankEq] using L.bank_minimum_slack)
    L.bank_fat_margin hMargin
    (L.capSourceGap.trans_le L.cap_local_gap) hBankPeriod
    (fun j => by simpa only [← hBankEq] using hBankWidth j)
    (by simpa only [← hBankEq] using (show U.bankMinimum ≤ stockRodMinimum U U.bankMinimum from le_max_left _ _))
    (by simpa only [← hBankEq] using (show U.bankMinimum ≤ stockRodClearance U U.bankMinimum from le_max_left _ _))
    (fun p => (X.source p).rod)
  let select := exists_actualOrdinaryBirth_of_atlases_four hP movie
  obtain ⟨boxes, born, hBoxStored, hBoxBank, hClearBank, hClearHeld, hClearRun⟩ :=
    select.choose_spec.2.2 M hM L V c.val hc true event (state k.val) (Finset.univ : Finset X.Key) X.parked
      (rightHeldActual Z H) (Sum.elim (fun _ => 0) (fun _ => 0)) occupied (V.forwardPriorAddress X) storedAtlas bankAtlas
      hStoredMachine (congrFun hBank) hStoredRead (hUnion.trans X.cover.symm) (fun p _ => hEach p)
      (V.forwardPriorAddress_injective X).injOn hAtlasCount hRegistry.symm L.registry_reserve_gap L.registry_bank_gap
  have hReserve (r : PhysicalRunIndex I kind) : (W.packet r).reserve = (pack.source r).packet.reserve := by rw [pack.packet_eq r]
  obtain ⟨N, clock, hHeight, hPhysical, hRunRead, hRunNative, hRunBank⟩ :=
    W.exists_inwardRunEventInputs pack.source V.runSidePositive U.machine.rawBound pack.width pack.packet_eq c.val hc V.localBank
      hLength hPark U.early.bottom_lt (V.top_lt.trans_le U.early.top_le) V.geom V.separated V.charge
      (V.padding.symm ▸ U.raw_event_pad) hShort (show L.cap.sourceGap + W.expansion ≤ clearance from
        (V.expansion.trans L.expansion_eq).symm ▸ L.cap_run_native_clear.trans V.clear)
      C k hClock Z.lanes Z.bank_stock.subset_base
  simp only [hDir, if_false, Bool.false_eq_true] at clock hHeight hRunRead
  obtain ⟨clock, hPhysical⟩ := clock.with_actual_static Z.bank_stock.subset_base Z.suffix_stationary
  have hPeriod : (M : ℕ) ∣ (S.band c.val).width := by
    simpa only [EventInterval.movieOriented_width] using clock.birth_period
  obtain ⟨hDis, hPorts, geometry⟩ := V.exists_ordinarySourceBatch pack born hDir hClearRun
    ((max_le U.bank_period (max_le U.cap_rod_period U.machine_rod_period)).trans U.ordinary_period_width)
    ((max_le U.bank_source_guard (max_le U.cap_clearance U.machine_clearance)).trans L.early_guard_buffer)
    (((le_max_right _ _).trans U.cap_guard).trans (((le_max_right _ _).trans U.source_guard).trans L.early_guard_station))
    hShort (by rw [L.expansion_eq]; simpa only [two_mul, Nat.add_assoc] using L.cap_run_pair_clear.trans V.clear)
  let rawRun := V.ordinaryRunBatch pack c.val
  let run := rawRun.castFaceDirection (by rw [hDir]) (show _ = !true from hDir)
  let ext := born.sources.weakenBounds U.raw_ordinary (show _ ≤ _ from le_rfl)
  let T := ext.append run hDis
  let nb (p : ι) := projectedLatticeBox (B p) movie
  let native0 := N.active.biUnion (fun p => (nb p).finsetCells)
  let native := native0 ∪ Z.lanes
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
    exact born.sourceExit p q (by simpa only [hDir, Bool.false_eq_true, if_false, if_true] using hActive)
  have hPriorBox (q : X.Key) : (X.parked q).footprint.IsNestedIn (bankAtlas.box (V.forwardPriorAddress X q)) := by
    rw [hBank]
    exact X.nested q
  have hBirthBank (p : Fin born.sources.count) (q : L.BankKey) (n : Fin 3) :
      Disjoint (V.localBank.box (q, n)).finsetCells (born.sources.orientedParkingClip p).footprint.finsetCells := by
    let slot : ForwardBankSlot (L := L) := ⟨(q,n), Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩⟩
    simpa only [hBank] using ((hClearBank p slot).disjoint_finsetCells (Int.natCast_nonneg _)).symm
  have hBirthHeld (p : Fin born.sources.count) (q : ArrayCarrier P) (hq : q ∈ (state k.val).carriers) :
      (born.sources.orientedParkingClip p).footprint.SeparatedBy (arrayFootprint movie ((state k.val).atom q) U.scale)
        (L.stationGuard : ℤ) := by
    obtain ⟨z, hn⟩ := hStoredAtom q hq
    exact ((hClearHeld p z).symm.mono_endpoints (fun j => ⟨(hn j).1, (hn j).2.2⟩)).symm
  have hHeldMachine : (state k.val).footprintSupport ⊆ V.grid.machine.finsetCells := by
    rw [← hStoredRead]
    intro x hx
    obtain ⟨z, _, hz⟩ := Finset.mem_biUnion.mp hx
    exact (hStoredMachine z).finsetCells_subset (storedAtlas.contains z hz)
  have hAllApart : Disjoint (Z.lanes ∪ prior) (state k.val).footprintSupport := by
    refine Finset.disjoint_left.mpr (fun x hx hh => ?_)
    obtain ⟨q, _, hq⟩ := Finset.mem_biUnion.mp (X.cover.symm ▸ hx)
    exact Finset.disjoint_left.mp ((W.bankFootprint_separated_machine V.localBank (X.key_mem q)
      (X.parked q).footprint (X.nested q)).disjoint_finsetCells (Int.natCast_nonneg _)) (hHeldMachine hh) hq
  have hAllRun : Disjoint (Z.lanes ∪ prior) released := by
    refine Finset.disjoint_left.mpr (fun x hx hh => ?_)
    obtain ⟨q, _, hq⟩ := Finset.mem_biUnion.mp (X.cover.symm ▸ hx)
    exact Finset.disjoint_left.mp (W.eventRunStationary_avoids_bank V.localBank c.val (X.key_mem q)
      (X.parked q).footprint (X.nested q)) hh hq
  have hRunComplement : released ⊆ (projectedLatticeBox A movie).finsetCells \ (native ∪ prior) :=
    W.releasedRunFootprint_complement (W.recoding_seam_physical_readback c.val hc hPark N).2
      (hAllRun.mono_left Finset.subset_union_right) (hAllRun.mono_left Finset.subset_union_left)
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
        · obtain ⟨J, _⟩ := born.exists_birthPlacement hPeriod
          exact ⟨J.tag q, J.nested q hq⟩
      exact (S.protectedRunBatch_heldClearance S.towardCollector pack.source V.runSidePositive U.machine.rawBound
        pack.width (runReserveApart pack) c.val W hReserve V.grid r f _ hn).lower_gap
        (Int.ofNat_le.mpr (L.capGapSpace.trans (by have hh := L.cap_space_reserve; omega)))
  have hPair : Pairwise fun p q : Fin T.count =>
      Disjoint (T.orientedParkingClip p).footprint.finsetCells (T.orientedParkingClip q).footprint.finsetCells :=
    fun _ _ hn => (geometry.pair hn).disjoint_finsetCells (Int.natCast_nonneg _)
  have hNativeDis (p : Fin T.count) : Disjoint (T.orientedParkingClip p).footprint.finsetCells native := by
    refine Finset.disjoint_left.mpr fun x hx hy => ?_
    rcases Finset.mem_union.mp hy with hy | hy
    · obtain ⟨q, hq, hy⟩ := Finset.mem_biUnion.mp hy
      exact Finset.disjoint_left.mp ((hSourceNative p q hq).disjoint_finsetCells (Int.natCast_nonneg _)) hx hy
    · have hm : x ∈ Z.lanes ∪ prior := Finset.mem_union_left _ hy
      obtain ⟨q, _, hy⟩ := Finset.mem_biUnion.mp (X.cover.symm ▸ hm)
      exact Finset.disjoint_left.mp ((hSourceFixed p q).disjoint_finsetCells (Int.natCast_nonneg _)) hx hy
  have hBirthFixed (p : Fin born.sources.count) :
      Disjoint (born.sources.orientedParkingClip p).footprint.finsetCells (Z.lanes ∪ prior) := by
    refine Finset.disjoint_left.mpr fun x hx hy => ?_
    obtain ⟨q, _, hy⟩ := Finset.mem_biUnion.mp (X.cover.symm ▸ hy)
    exact Finset.disjoint_left.mp (hBirthBank p (X.address q) (X.parked q).normal).symm hx ((X.nested q).finsetCells_subset hy)
  have hExtApart (p : Fin born.sources.count) : Disjoint (born.sources.orientedParkingClip p).footprint.finsetCells
      ((native ∪ prior) ∪ released) := by
    have hN : Disjoint (born.sources.orientedParkingClip p).footprint.finsetCells native0 :=
      Finset.disjoint_left.mpr fun _ hx hy => by
        obtain ⟨q, hq, hy⟩ := Finset.mem_biUnion.mp hy
        exact Finset.disjoint_left.mp ((hNativeSource p q hq).disjoint_finsetCells (Int.natCast_nonneg _)) hx hy
    have hR : Disjoint (born.sources.orientedParkingClip p).footprint.finsetCells released := by
      dsimp only [released]
      rw [← W.eventAssignedRuns_masks c.val]
      exact Finset.disjoint_left.mpr fun _ hx hy => by
        obtain ⟨q, _, hy⟩ := Finset.mem_biUnion.mp hy
        exact Finset.disjoint_left.mp ((hClearRun p q).disjoint_finsetCells (Int.natCast_nonneg _)) hx hy
    rw [show (native ∪ prior) ∪ released = (native0 ∪ (Z.lanes ∪ prior)) ∪ released by
      dsimp only [native]; ac_rfl]
    exact Finset.disjoint_union_right.mpr ⟨Finset.disjoint_union_right.mpr ⟨hN, hBirthFixed p⟩, hR⟩
  have hMask := W.inward_birthMask_avoids_held V.grid born.sources ((S.band c.val).movieOriented false) physical
    (state k.val).footprintSupport prior Z.lanes hHeldMachine (hAllApart.mono_left Finset.subset_union_right)
    (hAllApart.mono_left Finset.subset_union_left)
    (fun p => Finset.disjoint_left.mpr fun _ hx hy => by
      obtain ⟨q, hq, hy⟩ := Finset.mem_biUnion.mp hy
      exact Finset.disjoint_left.mp ((hBirthHeld p q hq).disjoint_finsetCells (Int.natCast_nonneg _)) hx hy) hPhysical
  have hSourcePhysical : Disjoint (reflectRegion movie 0 born.ports) physical := by
    refine Finset.disjoint_union_right.mpr ⟨reflectRegion_disjoint movie 0 born.portsDisjointPhysical, ?_⟩
    refine Finset.disjoint_left.mpr fun x hx hy => ?_
    have hFamily := born.sources.orientedParkingClip_cover
    change Finset.univ.biUnion (fun p => (born.sources.orientedParkingClip p).movieCells) = reflectRegion movie 0 born.ports at hFamily
    obtain ⟨p, _, hp⟩ := Finset.mem_biUnion.mp (hFamily.symm ▸ hx)
    have hBirth := born.positive
    have hSlab := hBirth.reserveSubset (Finset.mem_union_right _ (hFamily.symm ▸ hx))
    have hNew := Z.suffix_stationary ((S.band c.val).movieOriented false).lower ((S.band c.val).movieOriented false).width
      (clock.birth_start ▸ (C.cell_bounds k.isLt).1)
      (by have hw := ((S.band c.val).movieOriented false).width_cast
          have he := clock.birth_end
          have hr := clock.park_before_finish
          change ((S.recodingInterval c.val).movieOriented false).upper ≤ -S.outsideStart at hr
          have ho := ((S.recodingInterval c.val).movieOriented false).ordered
          omega)
    have hLane := hNew.2 ▸ Finset.mem_inter.mpr ⟨hy, hSlab⟩
    exact Finset.disjoint_left.mp (hBirthFixed p) ((mem_extrudedRegion _ _ _ _ _).mp hp).2.2
      (Finset.mem_union_left _ ((mem_extrudedRegion _ _ _ _ _).mp hLane).2.2)
  have hFresh (p : Fin T.count) (q : X.Key) : X.address q ≠ address (k, p.castLE hPorts) := by
    change Z.bank_stock.Key ⊕ X₀.Key at q
    rcases q with q | q
    · exact Z.bank_stock_apart q _
    · exact FixedBankCertificate.prefixKey_before D k.val (fun j hj => (history j hj).some.bank) k rfl q _
  have hStocks : T.count + Fintype.card X.Key ≤ (L.D.sizing solver.requests K).bankCount U.early K := by
    have h := X.key_card_plus_current
      (⟨fun p : Fin T.count => address (k, p.castLE hPorts), fun p q he =>
        Fin.ext (congrArg (fun a => a.2.val) (address.injective he))⟩) (fun _ => Finset.mem_univ _) (fun q p => hFresh p q)
    simpa only [Finset.card_univ, Fintype.card_fin, Nat.add_comm, (L.D.sizing solver.requests K).bankCount_exact U.early K] using h
  have hRoom (j : Fin 3) : (L.cap.positiveRoom : ℤ) ≤
      (projectedLatticeBox A movie).upper j - (projectedLatticeBox A movie).lower j := by
    have h := (L.cap.ambientFloor_bounds U.cap L.D.capCoarse).1.trans
      ((L.cap.ambientFloorWithFar_bounds U.cap L.D.capCoarse L.far B0 L.capWidth L.runExpansion).1.trans
        (L.cap_ambient.trans (L.machine.scheduleAmbient.trans V.size_le)))
    exact (Int.ofNat_le.mpr h).trans (V.ambient (movie.succAbove j))
  have hPlacement : ∀ store : ArrayBoundary P movie U.scale, store.carriers = (state k.val).carriers ∪ born.born.carriers →
      store.carriers.card ≤ (L.D.sizing solver.requests K).arrayCount K + solver.requests.extraCapNative ∧
      ∃ tag : ArrayCarrier P → MovieEndpointTag M (ActualOutsideMovieScalars.eventSlots K),
        (∀ p ∈ store.carriers, (arrayFootprint movie (store.atom p) U.scale).IsNestedIn (V.grid.room (tag p))) ∧
        ((store.carriers : Set (ArrayCarrier P)).Pairwise fun p q => tag p = tag q →
          (arrayFootprint movie (store.atom p) U.scale).SeparatedBy (arrayFootprint movie (store.atom q) U.scale)
            (L.ordinary.arrayGap : ℤ)) := by
    intro store hStore
    obtain ⟨old, hOld⟩ := H.placement
    obtain ⟨now, hNow⟩ := born.exists_birthPlacement hPeriod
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
    have hBoth : store.carriers.card ≤ Z.cap.carriers.card + (n + k.val + 1) * ((2 * K) * L.D.ordinary.arrayBound) := by
      rw [hStore, Nat.add_mul, Nat.one_mul, ← Nat.add_assoc]
      exact (Finset.card_union_le _ _).trans (Nat.add_le_add
        (by simpa only [Nat.mul_assoc] using hCountOld) hCountBorn)
    have hCount : store.carriers.card ≤ (L.D.sizing solver.requests K).arrayCount K :=
      (hBoth.trans (Nat.add_le_add Z.cap_count (Nat.mul_le_mul_right _
        ((F.originalIndex n hn k).isLt.trans_le F.endpoint_count_le)))).trans
        ((L.D.sizing solver.requests K).arrayCount_bounds K).2
    exact ⟨hCount.trans (Nat.le_add_right _ _), old.exists_storeTags now hStore (fun p hp q hq he =>
      (Nat.lt_irrefl (n + k.val)) (hOld p hp event (he.trans (hNow q hq))))⟩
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
  have hSelection (hSome : 0 < T.count) := V.exists_literalOrdinaryParking hM address k T hPorts (prior := prior) clock N X
    (state k.val) born.born bridge hSome hHeight
    (by simpa [T, EventInterval.movieOriented] using clock.birth_end.symm) hSourceBank
    (fun p X hn => Z.freshBank_avoids_physical (k, p.castLE hPorts) _ X hn)
    geometry hStocks hFresh (by
      ext x
      simp only [native, native0, prior, Finset.mem_union, Finset.mem_biUnion, or_assoc])
    hSourceNative hSourceFixed hPaddedHeld
    L.bank_stock_margin U.cap_terminal_port (L.capNativeGap.trans L.cap_placement_gap) L.ordinary_array_native_gap hRoom hPlacement
  have hRoomPair : Pairwise fun a b => (V.grid.room a).SeparatedBy (V.grid.room b) 1 := by
    have h := (L.capNativeGuard.trans_le (L.capNativeGap.trans L.cap_placement_gap))
    exact fun _ _ hn => (V.grid.roomPair hn).lower_gap (by exact_mod_cast h)
  obtain ⟨batch, next, hStrict, hBank, hNext, hPos⟩ := born.compile_owned_cell_and_state (static := Z.lanes) V.localBank address k H U.raw_ordinary
    run hDis hPorts clock rfl (by rw [L.ordinaryCount]) le_rfl hP hM (U.cutoff_pos.trans_le U.terminal_cutoff)
    U.scale_pos hRoomPair X₀.subset_base hRunComplement (W.eventRun_release_positive hP hM c.val hc)
    (hHeldMachine.trans V.grid.nested.finsetCells_subset) (L.sourceStock U.bankMinimum (projectedLatticeBox A movie))
    hStock hSourcePhysical hExtApart (fun p => ((hClip p).symm ▸ (hRunRead p).1).trans Finset.subset_union_left)
    (fun p => (hClip p).symm ▸ (hRunRead p).2.1) (fun p => (hClip p).symm ▸ (hRunRead p).2.2)
    hPair hNativeDis hSourceBank hSelection
    (by
      ext x
      have he := Finset.ext_iff.mp X.cover x
      simp only [prior, Finset.mem_union, Finset.mem_biUnion] at he ⊢
      rw [he]
      constructor
      · rintro (h | h | h)
        · exact Or.inl (Or.inl h)
        · exact Or.inr h
        · exact Or.inl (Or.inr h)
      · rintro ((h | h) | h)
        · exact Or.inl h
        · exact Or.inr (Or.inr h)
        · exact Or.inr (Or.inl h))
    hPhysical hMask
  have hRunSubset : reflectRegion movie 0 (backwardOwner pack c) ⊆ reflectRegion movie 0 W.wrappedPhysical :=
    reflectRegion_subset movie 0 (S.protectedRunBatch_region_subset_wrappedPhysical S.towardCollector pack.source
      V.runSidePositive U.machine.rawBound pack.width (runReserveApart pack) c.val W hReserve)
  have hOwned := hBank.some.restrictPhysical _ Finset.subset_union_left hRunSubset
  exact ⟨batch, next, hStrict, by simpa only [tag, hTag, Option.elim_some] using (show Nonempty _ from ⟨hOwned⟩),
    by simpa only [Nat.add_assoc] using hNext, hPos⟩

end ContinuousRectangleTilings.ActualDirectionalMoviePlan.Prepared
