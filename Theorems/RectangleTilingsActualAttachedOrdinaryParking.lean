import Theorems.RectangleTilingsActualAttachedOrdinaryBirth
import Theorems.RectangleTilingsPreparedOrdinarySourceBatch
import Theorems.RectangleTilingsActualPreparedAttachedCap
import Theorems.RectangleTilingsActualAttachedBirthSources

/-! Combine the actual attached birth with its scheduled run outlets and
the cap outlets, then use the fixed positive mixed parking compiler. -/
set_option autoImplicit false
set_option maxHeartbeats 23000000
set_option maxRecDepth 22000
noncomputable section

namespace ContinuousRectangleTilings.ActualDirectionalMoviePlan.Prepared.CapEmission

open ProjectedArray LiteralCohortTags ScheduledMovieRealization
open scoped Classical

variable {P : Finset (Box 4)} {M : ℕ+} {movie : Fin 4}
  {U : ActualDirectionalMovieStartup P M movie} {R : ActualDirectionalPlanRequests} {K B0 : ℕ}
  {L : ActualDirectionalMoviePlan U R K B0}
  {ι : Type} [DecidableEq ι] {A : HalfOpenLatticeBox 4} {I : Finset ι}
  {B : ι → HalfOpenLatticeBox 4} {kind : ι → DirectionalHoleKind movie} {top : ℕ}
  {S : ScheduledDirectionalMovie P A I B movie M kind U.floor.bottom top L.ScheduledLength
    (L.machine.schedule.gap K) K (L.machine.schedule.maxWidth K B0) (L.machine.schedule.expansion B0) U.early.oldSide U.early.oldCount}
  {W : ScheduledMovieRealization S} {phase : Site 3} {clearance size : ℕ}
  {V : L.Prepared W phase clearance size} {T : UpperCapRecodingWindow S} {event : Fin (ActualOutsideMovieScalars.eventSlots K)}
  (E : V.CapEmission T (some event)) (pack : InwardRunPackets (W := W) (L := L))

set_option linter.unusedVariables false in
theorem exists_attached_parking_from_birth
    (hM : ∀ Q ∈ P, ∀ j, (Q j : ℕ) ∣ (M : ℕ))
    (c : Finset (PhysicalMovieEvent ι)) (hc : c ∈ S.clusters) (hDir : S.towardCollector c = false)
    (hWindow : T.window = S.recodingInterval c) (hFace : T.window.upper = (S.band c).lower)
    (N : V.AttachedNative (T := T))
    {σ : Type} {boxes : σ → HalfOpenLatticeBox 3}
    (F : ActualOrdinaryBirth P M movie (projectedLatticeBox A movie) (S.band c) true V.grid.room event
      L.ordinary.mesh U.scale L.ordinary.arrayGap U.ordinaryWidth (4 * L.D.ordinary.maxPorts * max (2 * L.D.ordinaryBound) 2)
      L.D.ordinary.arrayBound (2 * L.D.ordinary.maxPorts) L.D.ordinary.reserve L.stationGuard L.D.ordinary.guard W.wrappedPhysical
      (E.initialArray.footprintSupport ∪ Finset.univ.biUnion (fun p => (E.source p).footprint.finsetCells)) boxes
      (parkedBandPorts (regularPhysicalMovieBandInventory I B movie kind (S.band c)) (S.band c).lower (S.band c).width
        (fun p => (S.band c).lower + (S.band c).upper - ((B p).lower movie + (((B p).upper movie - (B p).lower movie).toNat : ℤ)))
        (fun p => ((B p).upper movie - (B p).lower movie).toNat)) (fun p => projectedLatticeBox (B p) movie))
    (hBank : ∀ p (q : ForwardBankSlot (L := L)), (F.sources.footprint p).SeparatedBy (V.bank.box q.val) (L.stationGuard : ℤ))
    (hCap : ∀ p q, (F.sources.footprint p).SeparatedBy (E.source q).footprint (L.stationGuard : ℤ))
    (hHeldCap : ∀ p (q : ↥E.initialArray.carriers), (F.sources.footprint p).SeparatedBy
      (arrayFootprint movie (E.initialArray.atom q.val) U.scale) (L.stationGuard : ℤ))
    (hRun : ∀ p (q : ↥(W.eventAssignedRuns c)), (F.sources.footprint p).SeparatedBy (W.eventRunBase q.val) (L.stationGuard : ℤ))
    (held : ArrayBoundary P movie U.scale) (hHeldKeys : held.carriers = E.initialArray.carriers ∪ F.born.carriers)
    (hHeight : ∀ p ∈ held.carriers, held.height p ≤ (M : ℕ)) :
    let runRegion := S.protectedRunSourceRegion S.towardCollector pack.source c
    let region := F.ports ∪ runRegion
    let countBound := 4 * L.D.ordinary.maxPorts * max (2 * L.D.ordinaryBound) 2 + I.card * W.portBound
    ∃ ordinary : LiteralMoviePorts M movie T.window.upper U.machine.rawBound countBound false region,
    ∃ hBound : countBound ≤ backwardPorts (L := L),
    ∃ Z : V.AttachedCapParking E ordinary hBound N held,
      (∀ p, L.sourceStock U.bankMinimum (projectedLatticeBox A movie) (ordinary.orientedParkingClip p)) ∧
      (Pairwise fun p q => (ordinary.footprint p).SeparatedBy (ordinary.footprint q) (U.cap.separation : ℤ)) ∧
      (∀ p q, (E.source p).footprint.SeparatedBy (ordinary.footprint q) (U.cap.separation : ℤ)) ∧
      (∀ p (q : L.BankKey) j, Disjoint (V.bank.box (q, j)).finsetCells (ordinary.footprint p).finsetCells) ∧
      (∀ p q, q ∈ N.active → (ordinary.footprint p).SeparatedBy (projectedLatticeBox (B q) movie) (L.cap.sourceGap : ℤ)) ∧
      region ∩ W.wrappedPhysical = runRegion := by
  intro runRegion region countBound
  have hShort : L.machine.schedule.maxWidth K B0 + U.floor.bottom + top ≤ clearance := by
    have h := L.registry_clearance.trans V.clear
    have ht := V.top_lt.le
    unfold OrdinaryLateScalars.registryPhysicalClearance at h
    dsimp only at h
    omega
  have hCapPair : U.cap.separation ≤ U.sourceGuard :=
    ((le_max_right _ _).trans U.cap_guard).trans ((le_max_right _ _).trans U.source_guard)
  have hCapSpace : U.cap.separation ≤ L.cap.space := by
    have h := L.cap_native_gap
    unfold OrdinaryLateScalars.physicalNativeGap at h
    exact (hCapPair.trans L.early_guard_station).trans (by omega)
  obtain ⟨hDis, _, geometry⟩ := V.exists_ordinarySourceBatch pack F hDir hRun
    ((max_le U.bank_period (max_le U.cap_rod_period U.machine_rod_period)).trans U.ordinary_period_width)
    ((max_le U.bank_source_guard (max_le U.cap_clearance U.machine_clearance)).trans L.early_guard_buffer)
    (hCapPair.trans L.early_guard_station) hShort
    (by rw [L.expansion_eq]; simpa only [two_mul, Nat.add_assoc] using L.cap_run_pair_clear.trans V.clear)
  let rawRun := V.ordinaryRunBatch pack c
  let run := rawRun.castFaceDirection (by rw [hDir]) (show _ = !true from hDir)
  let ext := F.sources.weakenBounds U.raw_ordinary (show _ ≤ _ from le_rfl)
  let joined := ext.append run hDis
  let ordinary := joined.castFaceDirection hFace.symm rfl
  have hReserve (r : PhysicalRunIndex I kind) : (W.packet r).reserve = (pack.source r).packet.reserve := by rw [pack.packet_eq r]
  have hClip (p : Fin run.count) : run.orientedParkingClip p = rawRun.orientedParkingClip p :=
    rawRun.castFaceDirection_orientedClip _ _ p
  have hOrdClip (p : Fin ordinary.count) : ordinary.orientedParkingClip p = joined.orientedParkingClip p :=
    joined.castFaceDirection_orientedClip _ _ p
  have hChoose (p : Fin ordinary.count) :
      (∃ q : Fin F.sources.count, ordinary.orientedParkingClip p = F.sources.orientedParkingClip q) ∨
      (∃ q : Fin rawRun.count, ordinary.orientedParkingClip p = rawRun.orientedParkingClip q) := by
    rw [hOrdClip]
    have h := ext.append_orientedClip run hDis p
    cases he : ext.appendIndex run hDis p with
    | inl q => exact Or.inl ⟨q, by simpa only [joined, he, Sum.elim_inl, ext, LiteralMoviePorts.weakenBounds_orientedClip] using h⟩
    | inr q => exact Or.inr ⟨q, (by simpa only [joined, he, Sum.elim_inr] using h : _ = run.orientedParkingClip q).trans (hClip q)⟩
  have hBound : L.D.capPorts + countBound ≤ backwardPorts (L := L) := by
    dsimp only [countBound, backwardPorts, ActualOutsideMovieScalars.portsPerCell,
      ActualDirectionalCountedSources.sizing, ActualOutsideMovieScalars.capPorts]
    rw [L.ordinaryCount, V.runCount]
    have h := Nat.mul_le_mul_right U.early.runCount V.card_le
    omega
  have hFar : ∀ p : Fin joined.count, (U.machine.exteriorMinimum : ℤ) ≤
      (joined.orientedParkingClip p).footprint.upper (joined.orientedParkingClip p).normal -
        (joined.orientedParkingClip p).footprint.lower (joined.orientedParkingClip p).normal := by
    intro p
    let X := joined.orientedParkingClip p
    have hPos : 0 < X.normalLength := by
      have hm : 0 < stockRodMinimum U U.bankMinimum := U.cap_rod_pos.trans_le ((le_max_left _ _).trans (le_max_right _ _))
      have h := (Int.natCast_pos.mpr hm).trans_le ((geometry.rod p).minWidth X.normal)
      apply Int.natCast_pos.mp
      simpa only [X.normalLength_cast, PeriodicMovieClip.normalStart] using h
    have h := Int.ofNat_le.mpr (U.exterior_period.trans (Nat.le_of_dvd hPos X.normalLength_dvd))
    simpa only [X.normalLength_cast, PeriodicMovieClip.normalStart] using h
  have hStock (p : Fin ordinary.count) : L.sourceStock U.bankMinimum (projectedLatticeBox A movie) (ordinary.orientedParkingClip p) :=
    (hOrdClip p).symm ▸ L.sourceStock_of_unaryBatch geometry (max_le U.terminal_cutoff le_rfl)
      (U.cap_clear_normal.trans ((le_max_left _ _).trans (le_max_right _ _))) hFar p
  have hPair : Pairwise fun p q : Fin ordinary.count => (ordinary.footprint p).SeparatedBy (ordinary.footprint q) (U.cap.separation : ℤ) := by
    intro p q hn
    change (ordinary.orientedParkingClip p).footprint.SeparatedBy (ordinary.orientedParkingClip q).footprint _
    rw [hOrdClip p, hOrdClip q]
    exact geometry.pair hn
  let owner := S.protectedRunBatchAssignedOwner S.towardCollector pack.source V.runSidePositive U.machine.rawBound
    pack.width (runReserveApart pack) c W
  have hRunNest (p : Fin rawRun.count) : (rawRun.orientedParkingClip p).footprint.IsNestedIn (W.eventRunBase (owner p).val) :=
    (S.protectedRunBatch_exact_reserve S.towardCollector pack.source V.runSidePositive U.machine.rawBound
      pack.width (runReserveApart pack) c W hReserve p).2
  have hCross (p : E.Key) (q : Fin ordinary.count) : (E.source p).footprint.SeparatedBy (ordinary.footprint q) (U.cap.separation : ℤ) := by
    change (E.source p).footprint.SeparatedBy (ordinary.orientedParkingClip q).footprint _
    rcases hChoose q with ⟨r, hr⟩ | ⟨r, hr⟩
    · exact hr.symm ▸ (hCap r p).symm.lower_gap (Int.ofNat_le.mpr (hCapPair.trans L.early_guard_station))
    · have hs := E.clears_attached_run c hc hFace p (owner r)
      exact hr.symm ▸ ((hs.symm.mono_endpoints (fun j => ⟨(hRunNest r j).1, (hRunNest r j).2.2⟩)).symm.lower_gap
        (Int.ofNat_le.mpr hCapSpace))
  have hEventBank (p : Fin ordinary.count) (q : L.BankKey) (j : Fin 3) :
      Disjoint (V.bank.box (q, j)).finsetCells (ordinary.footprint p).finsetCells := by
    change Disjoint _ (ordinary.orientedParkingClip p).footprint.finsetCells
    rcases hChoose p with ⟨r, hr⟩ | ⟨r, hr⟩
    · let s : ForwardBankSlot (L := L) := ⟨(q,j), Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩⟩
      exact hr.symm ▸ ((hBank r s).disjoint_finsetCells (Int.natCast_nonneg _)).symm
    · exact hr.symm ▸ S.protectedRunBatch_avoids_bank S.towardCollector pack.source V.runSidePositive U.machine.rawBound
        pack.width (runReserveApart pack) c W hReserve V.bank r q (Finset.mem_univ _) j
  let N₀ : ScheduledWaitingInventory P A I B movie U.early.minimum B0 clearance kind (S.recodingInterval c).lower S.recodingHeight :=
    congrArg EventInterval.lower hWindow ▸ N
  have hActive : N₀.active = N.active := by
    have same {u v : ℤ} (h : u = v) (X : ScheduledWaitingInventory P A I B movie U.early.minimum B0 clearance kind u S.recodingHeight) :
      ((h ▸ X : ScheduledWaitingInventory P A I B movie U.early.minimum B0 clearance kind v S.recodingHeight)).active = X.active := by subst v; rfl
    exact same _ N
  have hNative (p : Fin ordinary.count) (q : ι) (hq : q ∈ N.active) :
      (ordinary.footprint p).SeparatedBy (projectedLatticeBox (B q) movie) (L.cap.sourceGap : ℤ) := by
    change (ordinary.orientedParkingClip p).footprint.SeparatedBy _ _
    rcases hChoose p with ⟨r, hr⟩ | ⟨r, hr⟩
    · exact hr.symm ▸ (F.attachedRecoding_nativeClear T c hc hDir hWindow hFace V.recoding_pos
        (S.band_bounds c hc).2.1 N r q hq).lower_gap (Int.ofNat_le.mpr L.ordinary_cap_source_gap)
    · exact hr.symm ▸ S.protectedRunBatch_nativeClearance S.towardCollector pack.source V.runSidePositive U.machine.rawBound
        pack.width (runReserveApart pack) c W hReserve hc V.recoding_pos N₀ (S.band_bounds c hc).2.1 V.geom U.early.minimum_pos
        (by have h := (S.band_bounds c hc).2.2.2; omega)
        ((V.expansion.trans L.expansion_eq).symm ▸ L.cap_run_native_clear.trans V.clear) V.separated r q (hActive.symm ▸ hq)
  have hPeriod : (M : ℕ) ∣ (S.band c).width := by
    apply Int.natCast_dvd_natCast.mp
    rw [(S.band c).width_cast]
    have h := S.event_phases c hc
    exact Int.modEq_iff_dvd.mp (h.1.trans h.2.symm)
  obtain ⟨new, hNew⟩ := F.exists_birthPlacement hPeriod
  let capTag := upperCapEndpointTag M (ActualOutsideMovieScalars.eventSlots K) top
  have hHeldRooms (q : ArrayCarrier P) (hq : q ∈ held.carriers) :
      ∃ t, (arrayFootprint movie (held.atom q) U.scale).IsNestedIn (V.grid.room t) := by
    rcases Finset.mem_union.mp (hHeldKeys ▸ hq) with hq | hq
    · exact ⟨capTag, E.held q hq⟩
    · exact ⟨new.tag q, new.nested q hq⟩
  have hHeldNest (q : ArrayCarrier P) (hq : q ∈ held.carriers) : (arrayFootprint movie (held.atom q) U.scale).IsNestedIn V.grid.machine := by
    obtain ⟨t, hn⟩ := hHeldRooms q hq
    exact fun j => ⟨(V.grid.roomNested t j).1.trans (hn j).1, (hn j).2.1, (hn j).2.2.trans (V.grid.roomNested t j).2.2⟩
  have hCapHeld (p : E.Key) (q : ArrayCarrier P) (hq : q ∈ held.carriers) :
      (E.source p).footprint.SeparatedBy (arrayFootprint movie (held.atom q) U.scale) (L.cap.sourceGap : ℤ) := by
    rcases Finset.mem_union.mp (hHeldKeys ▸ hq) with hq | hq
    · exact (E.sourceHeld p q hq).lower_gap (Int.ofNat_le.mpr L.capGapSpace)
    · have hNest (a : ArrayCarrier P) (ha : a ∈ F.born.carriers) : ∃ r : Fin (M : ℕ),
          (arrayFootprint movie (F.born.atom a) U.scale).IsNestedIn (V.grid.room (some event, true, r)) := by
        have hs := new.side a ha
        have ho := hNew a ha
        exact ⟨(new.tag a).2.2, by simpa only [← ho, ← hs, Prod.eta] using new.nested a ha⟩
      exact (E.clears_event_array hNest p q hq).lower_gap (Int.ofNat_le.mpr L.capGapSpace)
  have hEventHeld (p : Fin ordinary.count) (q : ArrayCarrier P) (hq : q ∈ held.carriers) :
      (ordinary.footprint p).SeparatedBy (arrayFootprint movie (held.atom q) U.scale) (L.cap.sourceGap : ℤ) := by
    change (ordinary.orientedParkingClip p).footprint.SeparatedBy _ _
    rcases hChoose p with ⟨r, hr⟩ | ⟨r, hr⟩
    · rw [hr]
      rcases Finset.mem_union.mp (hHeldKeys ▸ hq) with hq | hq
      · exact (hHeldCap r ⟨q, hq⟩).lower_gap (Int.ofNat_le.mpr L.ordinary_cap_source_gap)
      · exact (F.sourceBorn r q hq).lower_gap (Int.ofNat_le.mpr L.ordinary_cap_source_gap)
    · rw [hr]
      obtain ⟨t, ht⟩ := hHeldRooms q hq
      exact (S.protectedRunBatch_heldClearance S.towardCollector pack.source V.runSidePositive U.machine.rawBound
        pack.width (runReserveApart pack) c W hReserve V.grid r t _ ht).lower_gap
        (Int.ofNat_le.mpr (L.capGapSpace.trans (by have h := L.cap_space_reserve; omega)))
  have hHeldPair : (held.carriers : Set (ArrayCarrier P)).Pairwise fun p q =>
      (arrayFootprint movie (held.atom p) U.scale).SeparatedBy (arrayFootprint movie (held.atom q) U.scale) (L.cap.nativeGuard : ℤ) := by
    intro p hp q hq hn
    have hRoomGap := Int.ofNat_le.mpr (L.capNativeGap.trans L.cap_placement_gap)
    rcases Finset.mem_union.mp (hHeldKeys ▸ hp) with hp | hp <;> rcases Finset.mem_union.mp (hHeldKeys ▸ hq) with hq | hq
    · exact (E.heldPair hp hq hn).lower_gap (Int.ofNat_le.mpr L.capNativeGap)
    · exact (V.grid.nested_rooms_separated (E.held p hp) (new.nested q hq) (fun h => by
        have he := congrArg Prod.fst h
        rw [hNew q hq] at he
        cases he)).lower_gap hRoomGap
    · exact ((V.grid.nested_rooms_separated (E.held q hq) (new.nested p hp) (fun h => by
        have he := congrArg Prod.fst h
        rw [hNew p hp] at he
        cases he)).lower_gap hRoomGap).symm
    · by_cases h : new.tag p = new.tag q
      · exact (new.sameRoomSeparated hp hq hn h).lower_gap (Int.ofNat_le.mpr L.ordinary_array_native_gap)
      · exact (V.grid.nested_rooms_separated (new.nested p hp) (new.nested q hq) h).lower_gap hRoomGap
  have hBornCount : F.born.carriers.card ≤ (L.D.sizing R K).ordinaryArrays := by
    rw [F.catalogue.covers]
    calc
      _ ≤ (Finset.univ : Finset F.catalogue.Slot).card * L.D.ordinary.arrayBound := by
        apply Finset.card_biUnion_le_card_mul
        exact fun p _ => F.local_count p
      _ ≤ _ := by
        rw [Finset.card_univ]
        exact Nat.mul_le_mul_right _ (F.cut_count.trans (by rw [L.ordinaryCount]))
  have hHeldCount : held.carriers.card ≤ (L.D.sizing R K).arrayCount K := by
    rw [hHeldKeys]
    have hSlot : 0 < ActualOutsideMovieScalars.eventSlots K := by unfold ActualOutsideMovieScalars.eventSlots; omega
    exact (Finset.card_union_le _ _).trans ((Nat.add_le_add E.output.array_count
      (hBornCount.trans (Nat.le_mul_of_pos_left _ hSlot))).trans ((L.D.sizing R K).arrayCount_bounds K).2)
  obtain ⟨Z⟩ := V.exists_attachedCapParking E ordinary hM hBound N held hStock hPair hCross hEventBank hHeight
    hHeldCount hHeldNest hHeldPair hCapHeld hEventHeld hNative
  have hRunIn := S.protectedRunBatch_region_subset_wrappedPhysical S.towardCollector pack.source V.runSidePositive
    U.machine.rawBound pack.width (runReserveApart pack) c W hReserve
  have hOwned : region ∩ W.wrappedPhysical = runRegion := by
    dsimp only [region]
    rw [Finset.union_inter_distrib_right, Finset.disjoint_iff_inter_eq_empty.mp F.portsDisjointPhysical,
      Finset.empty_union, Finset.inter_eq_left.mpr hRunIn]
  exact ⟨ordinary, (Nat.le_add_left _ _).trans hBound, Z, hStock, hPair, hCross, hEventBank, hNative, hOwned⟩

end ContinuousRectangleTilings.ActualDirectionalMoviePlan.Prepared.CapEmission
