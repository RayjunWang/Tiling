import Theorems.RectangleTilingsForwardPrefixAtlases
import Theorems.RectangleTilingsActualFullBandOrdinaryBirth

/-! Apply the count-first ordinary birth compiler at the actual scheduled
cluster, with the atlas of exactly the consumed earlier history. -/
set_option autoImplicit false
set_option maxHeartbeats 16500000
set_option maxRecDepth 19000
noncomputable section

namespace ContinuousRectangleTilings.LiteralCohortTags.ActualOrdinaryBirth

open ProjectedArray

theorem exists_at_scale {σ ι : Type} {P : Finset (Box 4)} {M : ℕ+} {movie : Fin 4} {A : HalfOpenLatticeBox 3}
    {V : EventInterval} {reverse : Bool} {events : ℕ} {room : MovieEndpointTag M events → HalfOpenLatticeBox 3}
    {event : Fin events} {mesh scale scale' gap width ports arrays cuts reserve stationGuard : ℕ} {guard : ℤ}
    {physical : Finset (Site 4)} {stationary : Finset (Site 3)} {boxes : σ → HalfOpenLatticeBox 3}
    {keys : Finset ι} {exit : ι → HalfOpenLatticeBox 3}
    (Q : ActualOrdinaryBirth P M movie A V reverse room event mesh scale gap width ports arrays cuts reserve stationGuard guard
      physical stationary boxes keys exit) (h : scale = scale')
    (Z : (p : Fin Q.sources.count) → Prop) (hZ : ∀ p, Z p) :
    ∃ Q' : ActualOrdinaryBirth P M movie A V reverse room event mesh scale' gap width ports arrays cuts reserve stationGuard guard
      physical stationary boxes keys exit, Q'.ports = Q.ports ∧
      ∃ e : Fin Q'.sources.count → Fin Q.sources.count,
        ∀ p, (Q'.sources.footprint p) = (Q.sources.footprint (e p)) ∧ Z (e p) := by
  subst scale'
  exact ⟨Q, rfl, id, fun p => ⟨rfl, hZ p⟩⟩

end ContinuousRectangleTilings.LiteralCohortTags.ActualOrdinaryBirth

namespace ContinuousRectangleTilings.ActualDirectionalMoviePlan.Prepared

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
  (V : L.Prepared W phase clearance size)

def registryGapNeed : ℕ :=
  max (1 + L.ordinary.registryGrowth U.registryMinimum L.runExpansion)
    (L.ordinary.physicalNativeGap (L.machine.schedule.maxWidth K B0) L.stationWidth L.stationCount)

theorem scheduled_width_ge_ordinary_bound : B0 ≤ L.machine.schedule.maxWidth K B0 := by
  let pad := U.early.padding + L.machine.schedule.collar K
  have h := eventClusterWorkBound_mono B0 pad M L.machine.schedule.work_mono (Nat.zero_le (3 * K))
  exact (show B0 ≤ eventClusterWorkBound B0 pad M L.machine.schedule.work 0 by
    unfold eventClusterWorkBound eventClusterHullBound
    dsimp only
    omega).trans h

theorem exists_actualOrdinaryBirth_of_atlases_four {P : Finset (Box 4)} (hP : TwoAxisCondition P) (movie : Fin 4) :
    ∃ registryMinimum : ℕ, 0 < registryMinimum ∧
    registryMinimum = (exists_actualOrdinaryBirthDriver_four hP movie).choose ∧
    ∀ (M : ℕ+) (hM : ∀ T ∈ P, ∀ j, (T j : ℕ) ∣ (M : ℕ))
      {U : ActualDirectionalMovieStartup P M movie} {R : ActualDirectionalPlanRequests} {K B0 : ℕ}
      (L : ActualDirectionalMoviePlan U R K B0)
      {ι : Type} [DecidableEq ι] {A : HalfOpenLatticeBox 4} {I : Finset ι}
      {B : ι → HalfOpenLatticeBox 4} {kind : ι → DirectionalHoleKind movie} {top : ℕ}
      {S : ScheduledDirectionalMovie P A I B movie M kind U.floor.bottom top L.ScheduledLength
        (L.machine.schedule.gap K) K (L.machine.schedule.maxWidth K B0) (L.machine.schedule.expansion B0) U.early.oldSide U.early.oldCount}
      {W : ScheduledMovieRealization S} {phase : Site 3} {clearance size : ℕ}
      (V : L.Prepared W phase clearance size) (c : Finset (PhysicalMovieEvent ι)) (hc : c ∈ S.clusters)
      (reverse : Bool) (event : Fin (ActualOutsideMovieScalars.eventSlots K))
      (held : ArrayBoundary P movie U.scale)
      {σ κ : Type} [Fintype σ] (clips : Finset κ) (clip : κ → PeriodicMovieClip M movie)
      (actual : σ → Finset (Site 3)) (normal : σ → Fin 3)
      (occupied : ForwardBankSlot (L := L) → Option (PeriodicMovieClip M movie))
      (address : κ → ForwardBankSlot (L := L)),
    let base := projectedLatticeBox A movie
    let V₀ := S.band c
    let regular := regularPhysicalMovieBandInventory I B movie kind V₀
    let len (p : ι) := ((B p).upper movie - (B p).lower movie).toNat
    let level (p : ι) := if reverse then V₀.lower + V₀.upper - ((B p).lower movie + (len p : ℤ)) else (B p).lower movie
    let run := ↥(W.eventAssignedRuns c)
    let slots := ForwardBankSlot (L := L)
    let bankActual := fun p : slots => PreselectedTransverseLanes.occupiedFootprint (occupied p)
    ∀ (storedAtlas : OrdinaryStationaryAtlas (deleteAxisPalette P movie) base 0 L.ordinary.mesh L.ordinary.chartFat L.storedWidth actual normal)
      (bankAtlas : OrdinaryStationaryAtlas (deleteAxisPalette P movie) base 0 L.ordinary.mesh L.ordinary.chartFat
        (L.machine.spatial.bankSide + 2) bankActual (fun p => p.val.2)),
    (∀ p : σ, (storedAtlas.box p).IsNestedIn V.grid.machine) →
    (∀ p : slots, bankAtlas.box p = V.bank.box p.val) →
    Finset.univ.biUnion actual = held.footprintSupport →
    Finset.univ.biUnion bankActual = clips.biUnion (fun p => (clip p).footprint.finsetCells) →
    (∀ p ∈ clips, occupied (address p) = some (clip p)) → (clips : Set κ).InjOn address →
    Fintype.card σ ≤ (L.D.sizing R K).arrayCount K + ActualOutsideMovieScalars.eventSlots K * (2 * K) →
    registryMinimum = U.registryMinimum → registryGapNeed (L := L) ≤ L.machine.spatial.reserveGap →
    registryGapNeed (L := L) ≤ L.machine.spatial.bankGap →
    ∃ boxes : (run ⊕ (σ ⊕ slots)) → HalfOpenLatticeBox 3,
    ∃ birth : ActualOrdinaryBirth P M movie base V₀ reverse V.grid.room event L.ordinary.mesh U.scale
      L.ordinary.arrayGap U.ordinaryWidth (4 * L.D.ordinary.maxPorts * max (2 * L.D.ordinaryBound) 2)
      L.D.ordinary.arrayBound (2 * L.D.ordinary.maxPorts) L.D.ordinary.reserve L.stationGuard L.D.ordinary.guard
      W.wrappedPhysical (held.footprintSupport ∪ clips.biUnion (fun p => (clip p).footprint.finsetCells)) boxes
      (parkedBandPorts regular V₀.lower V₀.width level len) (fun p => projectedLatticeBox (B p) movie),
    (∀ p : σ, boxes (.inr (.inl p)) = storedAtlas.box p) ∧
    (∀ p : slots, boxes (.inr (.inr p)) = bankAtlas.box p) ∧
    (∀ p q, (birth.sources.footprint p).SeparatedBy (bankAtlas.box q) (L.stationGuard : ℤ)) ∧
    (∀ p q, (birth.sources.footprint p).SeparatedBy (storedAtlas.box q) (L.stationGuard : ℤ)) ∧
    (∀ p (q : run), (birth.sources.footprint p).SeparatedBy (W.eventRunBase q.val) (L.stationGuard : ℤ)) := by
  let select := exists_actualFullBandOrdinaryBirth_four hP movie
  let registryMinimum := select.choose
  have build := select.choose_spec.2.2
  refine ⟨registryMinimum, select.choose_spec.1, select.choose_spec.2.1, ?_⟩
  intro M hM U R K B0 L ι _ A I B kind top S W phase clearance size V c hc reverse event held σ κ _ clips clip actual normal
    occupied address base V₀ regular len level run slots bankActual storedAtlas bankAtlas hStore hBank hHeld hFoot hAddress
    hInject hCount hRegEq hReserveGap hBankGap
  have hMin : registryMinimum ≤ L.D.ordinary.physicalMinimum := by
    rw [hRegEq, L.ordinaryPhysical]
    exact U.registry_physical
  have hMesh : registryMinimum ≤ L.ordinary.mesh := hRegEq.symm ▸ L.station_mesh
  have hGeom : ∀ p ∈ I, DirectionalHoleAdmissible A (B p) movie M L.D.ordinary.physicalMinimum
      (L.machine.schedule.maxWidth K B0) clearance (kind p) := by
    rw [L.ordinaryPhysical]
    exact fun p hp => (V.geom p hp).weaken U.min_ordinary (scheduled_width_ge_ordinary_bound (L := L)) le_rfl
  have hClear : L.ordinary.registryPhysicalClearance registryMinimum W.expansion L.storedWidth
      (L.machine.spatial.bankSide + 2) (L.machine.schedule.maxWidth K B0) L.stationCount
      (L.machine.schedule.maxWidth K B0) U.floor.bottom top ≤ clearance := by
    rw [hRegEq, V.expansion, L.expansion_eq]
    have hregistered := L.registry_clearance.trans V.clear
    unfold OrdinaryLateScalars.registryPhysicalClearance at hregistered ⊢
    dsimp only at hregistered ⊢
    have hTop := V.top_lt.le
    omega
  have hWide : ∀ j, (L.ordinary.registryAmbientWidth registryMinimum W.expansion L.storedWidth
      (L.machine.spatial.bankSide + 2) (L.machine.schedule.maxWidth K B0) L.stationCount : ℤ) ≤ base.upper j - base.lower j := by
    intro j
    rw [hRegEq, V.expansion, L.expansion_eq]
    exact (Int.ofNat_le.mpr (L.registry_ambient.trans V.size_le)).trans (V.ambient (movie.succAbove j))
  have hSlotCard : Fintype.card slots = 3 * (L.D.sizing R K).bankCount U.early K := by
    dsimp only [slots, ForwardBankSlot]
    rw [Fintype.card_coe]
    change ((Finset.univ : Finset L.BankKey) ×ˢ (Finset.univ : Finset (Fin 3))).card = _
    rw [Finset.card_product, Finset.card_univ, Finset.card_univ, Fintype.card_fin,
      (L.D.sizing R K).bankCount_exact U.early K, Nat.mul_comm]
  have hStation : I.card + Fintype.card σ + Fintype.card slots ≤ L.stationCount := by
    rw [L.station_count, hSlotCard]
    have hI := V.card_le
    omega
  have hTime : max (max U.phase.lower L.D.ordinary.minimum) U.phase.upper ≤ S.padding := by
    rw [V.padding, L.ordinaryMinimum]
    exact max_le U.ordinary_lower U.ordinary_upper
  have hRegGap : max (1 + L.ordinary.registryGrowth registryMinimum W.expansion)
      (L.ordinary.physicalNativeGap (L.machine.schedule.maxWidth K B0)
        (L.ordinary.registryStationaryWidth registryMinimum W.expansion L.storedWidth (L.machine.spatial.bankSide + 2))
        L.stationCount) = registryGapNeed (L := L) := by
    rw [hRegEq, V.expansion, L.expansion_eq, ← L.station_width]
    rfl
  have hRoom : L.ordinary.roomWidth (L.machine.schedule.maxWidth K B0)
      (L.ordinary.registryStationaryWidth registryMinimum W.expansion L.storedWidth (L.machine.spatial.bankSide + 2))
      L.stationCount (L.rooms.roomMarginNeed L.machine.arrayGap) ≤ L.machine.side := by
    rw [hRegEq, V.expansion, L.expansion_eq, ← L.station_width]
    exact L.ordinary_side
  have hBankPos : 0 < L.machine.spatial.bankGap := by unfold registryGapNeed at hBankGap; omega
  have castFootprint {scale scale' : ℕ} (h : scale = scale') (X : ArrayBoundary P movie scale) :
      ((h ▸ X : ArrayBoundary P movie scale')).footprintSupport = X.footprintSupport := by cases h; rfl
  let held' : ArrayBoundary P movie L.D.ordinary.scale := L.ordinaryScale.symm ▸ held
  have hRead : held'.footprintSupport = held.footprintSupport := castFootprint _ held
  obtain ⟨boxes, birth, hBoxStored, hBoxBank, hClearBank, hClearStored, hClearRun⟩ :=
    build M hM L.D.ordinary L.ordinaryFat L.ordinaryClear L.ordinaryArrayRequest L.stationMinimum L.stationGuard
    L.ordinary U.phase U.ordinaryWidth L.D.ordinaryBound L.stationCount L.ordinaryCompile W c hc reverse clearance
    hGeom V.separated V.charge held' clips clip actual normal V.grid V.bank occupied address L.storedWidth
    (L.machine.spatial.bankSide + 2) (L.rooms.roomMarginNeed L.machine.arrayGap) event storedAtlas bankAtlas
    hStore hBank (hRead.symm ▸ hHeld) hFoot hAddress hInject (L.ordinaryCount.symm ▸ V.card_le) hStation hMin hMesh hClear hWide
    (hRegGap.symm ▸ hReserveGap) (hRegGap.symm ▸ hBankGap)
    hBankPos L.ordinary_inset hRoom hTime
  rw [← hRead]
  obtain ⟨Q, _, e, h⟩ := birth.exists_at_scale L.ordinaryScale _ (fun p =>
    And.intro (hClearBank p) (And.intro (hClearStored p) (hClearRun p)))
  exact ⟨boxes, Q, hBoxStored, hBoxBank, fun p q => (h p).1.symm ▸ (h p).2.1 q,
    fun p q => (h p).1.symm ▸ (h p).2.2.1 q, fun p q => (h p).1.symm ▸ (h p).2.2.2 q⟩

end ContinuousRectangleTilings.ActualDirectionalMoviePlan.Prepared
