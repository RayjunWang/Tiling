import Theorems.RectangleTilingsPreparedOrdinaryBirth

/-! Use the same ordinary registry for an attached cap cut. The external
bank atlas can include the exact still-moving cap pipes in addition to the
literal reserved parking slots. -/
set_option autoImplicit false
set_option maxHeartbeats 15500000
set_option maxRecDepth 19500
noncomputable section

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

theorem exists_actualOrdinaryBirth_with_externalBank (hP : TwoAxisCondition P)
    (hM : ∀ T ∈ P, ∀ j, (T j : ℕ) ∣ (M : ℕ))
    (hRegistry : (exists_actualOrdinaryBirth_of_atlases_four hP movie).choose = U.registryMinimum)
    (c : Finset (PhysicalMovieEvent ι)) (hc : c ∈ S.clusters) (reverse : Bool)
    (event : Fin (ActualOutsideMovieScalars.eventSlots K)) (held : ArrayBoundary P movie U.scale)
    {σ τ κ : Type} [Fintype σ] [Fintype τ] (clips : Finset κ) (clip : κ → PeriodicMovieClip M movie)
    (storedActual : σ → Finset (Site 3)) (storedNormal : σ → Fin 3)
    (occupied : τ → Option (PeriodicMovieClip M movie)) (bankNormal : τ → Fin 3) (address : κ → τ) :
    let base := projectedLatticeBox A movie
    let birthBand := S.band c
    let regular := regularPhysicalMovieBandInventory I B movie kind birthBand
    let len (p : ι) := ((B p).upper movie - (B p).lower movie).toNat
    let level (p : ι) := if reverse then birthBand.lower + birthBand.upper - ((B p).lower movie + (len p : ℤ)) else (B p).lower movie
    let run := ↥(W.eventAssignedRuns c)
    let bankActual := fun p : τ => PreselectedTransverseLanes.occupiedFootprint (occupied p)
    let near := L.ordinary.physicalNativeGap (L.machine.schedule.maxWidth K B0) L.stationWidth L.stationCount
    let grow := L.ordinary.registryGrowth U.registryMinimum L.runExpansion
    ∀ (storedAtlas : OrdinaryStationaryAtlas (deleteAxisPalette P movie) base 0 L.ordinary.mesh L.ordinary.chartFat
        L.storedWidth storedActual storedNormal)
      (bankAtlas : OrdinaryStationaryAtlas (deleteAxisPalette P movie) base 0 L.ordinary.mesh L.ordinary.chartFat
        (L.machine.spatial.bankSide + 2) bankActual bankNormal),
    (∀ p : σ, (storedAtlas.box p).IsNestedIn V.grid.machine) →
    (∀ p q, (storedAtlas.box p).SeparatedBy (bankAtlas.box q) 1) →
    (∀ (p : run) (q : τ), (W.eventRunBase p.val).SeparatedBy (bankAtlas.box q) (1 + (grow : ℤ))) →
    (∀ p ∈ regular, ∀ q : τ, (projectedLatticeBox (B p) movie).SeparatedBy (bankAtlas.box q) (near : ℤ)) →
    Finset.univ.biUnion storedActual = held.footprintSupport →
    Finset.univ.biUnion bankActual = clips.biUnion (fun p => (clip p).footprint.finsetCells) →
    (∀ p ∈ clips, occupied (address p) = some (clip p)) → (clips : Set κ).InjOn address →
    I.card + Fintype.card σ + Fintype.card τ ≤ L.stationCount →
    ∃ boxes : (run ⊕ (σ ⊕ τ)) → HalfOpenLatticeBox 3,
    ∃ birth : ActualOrdinaryBirth P M movie base birthBand reverse V.grid.room event L.ordinary.mesh U.scale
      L.ordinary.arrayGap U.ordinaryWidth (4 * L.D.ordinary.maxPorts * max (2 * L.D.ordinaryBound) 2)
      L.D.ordinary.arrayBound (2 * L.D.ordinary.maxPorts) L.D.ordinary.reserve L.stationGuard L.D.ordinary.guard
      W.wrappedPhysical (held.footprintSupport ∪ clips.biUnion (fun p => (clip p).footprint.finsetCells)) boxes
      (parkedBandPorts regular birthBand.lower birthBand.width level len) (fun p => projectedLatticeBox (B p) movie),
    (∀ p : σ, boxes (.inr (.inl p)) = storedAtlas.box p) ∧
    (∀ p : τ, boxes (.inr (.inr p)) = bankAtlas.box p) ∧
    (∀ p q, (birth.sources.footprint p).SeparatedBy (bankAtlas.box q) (L.stationGuard : ℤ)) ∧
    (∀ p q, (birth.sources.footprint p).SeparatedBy (storedAtlas.box q) (L.stationGuard : ℤ)) ∧
    (∀ p (q : run), (birth.sources.footprint p).SeparatedBy (W.eventRunBase q.val) (L.stationGuard : ℤ)) := by
  intro base birthBand regular len level run bankActual near grow storedAtlas bankAtlas hStore hBankStore hRunBank hNativeBank
    hHeld hFoot hAddress hInject hCount
  let select := exists_actualOrdinaryBirthDriver_four hP movie
  let minimum := select.choose
  have hMinEq : minimum = U.registryMinimum := ((exists_actualOrdinaryBirth_of_atlases_four hP movie).choose_spec.2.1).symm.trans hRegistry
  have hMin : minimum ≤ L.D.ordinary.physicalMinimum := by
    rw [hMinEq, L.ordinaryPhysical]
    exact U.registry_physical
  have hMesh : minimum ≤ L.ordinary.mesh := hMinEq.symm ▸ L.station_mesh
  have hGeom : ∀ p ∈ I, DirectionalHoleAdmissible A (B p) movie M L.D.ordinary.physicalMinimum
      (L.machine.schedule.maxWidth K B0) clearance (kind p) := by
    rw [L.ordinaryPhysical]
    exact fun p hp => (V.geom p hp).weaken U.min_ordinary (scheduled_width_ge_ordinary_bound (L := L)) le_rfl
  have hClear : L.ordinary.registryPhysicalClearance minimum W.expansion L.storedWidth
      (L.machine.spatial.bankSide + 2) (L.machine.schedule.maxWidth K B0) L.stationCount
      (L.machine.schedule.maxWidth K B0) U.floor.bottom top ≤ clearance := by
    rw [hMinEq, V.expansion, L.expansion_eq]
    have h := L.registry_clearance.trans V.clear
    unfold OrdinaryLateScalars.registryPhysicalClearance at h ⊢
    dsimp only at h ⊢
    have ht := V.top_lt.le
    omega
  have hWide : ∀ j, (L.ordinary.registryAmbientWidth minimum W.expansion L.storedWidth
      (L.machine.spatial.bankSide + 2) (L.machine.schedule.maxWidth K B0) L.stationCount : ℤ) ≤ base.upper j - base.lower j := by
    intro j
    rw [hMinEq, V.expansion, L.expansion_eq]
    exact (Int.ofNat_le.mpr (L.registry_ambient.trans V.size_le)).trans (V.ambient (movie.succAbove j))
  obtain ⟨hReach, hReach', hReachWide, hGrow, hWidth, hBandG, hRunPair, hNative, hClear, hWide⟩ :=
    L.ordinary.registry_bounds base minimum W.expansion L.storedWidth (L.machine.spatial.bankSide + 2)
      (L.machine.schedule.maxWidth K B0) L.stationCount (L.machine.schedule.maxWidth K B0)
      U.floor.bottom top clearance hClear hWide
  let reach := L.ordinary.registryReach minimum W.expansion
  have hGrowEq : L.ordinary.registryGrowth minimum W.expansion = grow := by
    rw [hMinEq, V.expansion, L.expansion_eq]
  have hWidthEq : L.ordinary.registryStationaryWidth minimum W.expansion L.storedWidth (L.machine.spatial.bankSide + 2) = L.stationWidth := by
    rw [hMinEq, V.expansion, L.expansion_eq, L.station_width]
  have hRoom : L.ordinary.roomWidth (L.machine.schedule.maxWidth K B0)
      (L.ordinary.registryStationaryWidth minimum W.expansion L.storedWidth (L.machine.spatial.bankSide + 2))
      L.stationCount (L.rooms.roomMarginNeed L.machine.arrayGap) ≤ L.machine.side := hWidthEq.symm ▸ L.ordinary_side
  have hC : c ∈ S.ordered := List.mem_toFinset.mp (S.order_cover.symm ▸ hc)
  have hBand := S.band_bounds c hc
  have hPeriod : (M : ℕ) ∣ birthBand.width := by
    apply Int.natCast_dvd_natCast.mp
    rw [birthBand.width_cast]
    have h := S.event_phases c hc
    exact Int.modEq_iff_dvd.mp (h.1.trans h.2.symm)
  have hWidthInt : birthBand.upper - birthBand.lower ≤ (L.machine.schedule.maxWidth K B0 : ℤ) :=
    birthBand.width_cast ▸ Int.ofNat_le.mpr hBand.2.2.2
  have hShort : birthBand.width + U.floor.bottom + top ≤ clearance := by
    dsimp only [birthBand]
    have h := hBand.2.2.2
    omega
  have hPadding : max (max U.phase.lower L.D.ordinary.minimum) U.phase.upper ≤ S.padding := by
    rw [V.padding, L.ordinaryMinimum]
    exact max_le U.ordinary_lower U.ordinary_upper
  have hCut := S.oriented_ordinary_cut_padding c hC birthBand ⟨le_rfl, le_rfl⟩ reverse
    (max U.phase.lower L.D.ordinary.minimum) U.phase.upper
    (by simpa only [birthBand, sub_self, zero_add] using Int.ofNat_le.mpr hPadding)
    (by simpa only [birthBand, sub_self, zero_add] using Int.ofNat_le.mpr hPadding)
  have hRawRun (p : run) : W.eventRunBase p.val = projectedLatticeBox (W.physicalBox p.val.val) movie := by
    rw [W.physicalBox_eq_run p.val]
    rfl
  have hRunStore (p : run) (q : σ) : (W.eventRunBase p.val).SeparatedBy (storedAtlas.box q) (1 + (grow : ℤ)) := by
    rw [hRawRun]
    exact (((V.grid.originalAvoid p.val.val p.val.property.1).mono_endpoints
      (fun j => ⟨(hStore q j).1, (hStore q j).2.2⟩)).symm).lower_gap
      (by exact_mod_cast (le_max_left _ _).trans L.registry_reserve_gap)
  have hNativeStore (p : ι) (hp : p ∈ regular) (q : σ) :
      (projectedLatticeBox (B p) movie).SeparatedBy (storedAtlas.box q) (near : ℤ) := by
    have h := (mem_regularPhysicalMovieBandInventory I B movie kind birthBand p).mp hp
    have ha := (V.grid.originalAvoid p h.1.1).mono_endpoints (fun j => ⟨(hStore q j).1, (hStore q j).2.2⟩)
    rw [W.physicalBox_eq_native p h.2] at ha
    exact ha.symm.lower_gap (Int.ofNat_le.mpr ((le_max_right _ _).trans L.registry_reserve_gap))
  have castFootprint {scale scale' : ℕ} (h : scale = scale') (X : ArrayBoundary P movie scale) :
      ((h ▸ X : ArrayBoundary P movie scale')).footprintSupport = X.footprintSupport := by cases h; rfl
  let held' : ArrayBoundary P movie L.D.ordinary.scale := L.ordinaryScale.symm ▸ held
  have hRead : held'.footprintSupport = held.footprintSupport := castFootprint _ held
  obtain ⟨boxes, birth, hBoxStored, hBoxBank, hClearBank, hClearStored, hClearRun⟩ := select.choose_spec.2 M hM
    L.D.ordinary L.ordinaryFat L.ordinaryClear L.ordinaryArrayRequest L.stationMinimum L.stationGuard L.ordinary
    U.phase U.ordinaryWidth L.D.ordinaryBound L.stationCount L.ordinaryCompile
    A I B kind U.floor.bottom top L.ScheduledLength (L.machine.schedule.gap K) K (L.machine.schedule.maxWidth K B0)
    (L.machine.schedule.expansion B0) U.early.oldSide U.early.oldCount S W c hC birthBand ⟨le_rfl, le_rfl⟩ hBand.2.1
    reverse (L.machine.schedule.maxWidth K B0) clearance hGeom V.separated V.charge
    held' clips clip storedActual storedNormal occupied bankNormal address L.storedWidth (L.machine.spatial.bankSide + 2)
    reach (L.rooms.roomMarginNeed L.machine.arrayGap) I (fun p => projectedLatticeBox (W.physicalBox p) movie) V.grid event
    storedAtlas bankAtlas hBankStore (hRead.symm ▸ hHeld) hFoot hAddress hInject (L.ordinaryCount.symm ▸ V.card_le)
    hCount hPeriod hMin hMesh hReach hReach' hReachWide hGrow hWidth hShort
    hRunPair hNative (by simpa only [← hGrowEq] using hRunStore) (by simpa only [← hGrowEq] using hRunBank)
    (by simpa only [near, ← hWidthEq] using hNativeStore) (by simpa only [near, ← hWidthEq] using hNativeBank)
    hWidthInt hClear hWide L.ordinary_inset hRoom hCut
  rw [← hRead]
  obtain ⟨Q, _, e, h⟩ := birth.exists_at_scale L.ordinaryScale _ (fun p =>
    And.intro (hClearBank p) (And.intro (hClearStored p) (hClearRun p)))
  exact ⟨boxes, Q, hBoxStored, hBoxBank, fun p q => (h p).1.symm ▸ (h p).2.1 q,
    fun p q => (h p).1.symm ▸ (h p).2.2.1 q, fun p q => (h p).1.symm ▸ (h p).2.2.2 q⟩

end ContinuousRectangleTilings.ActualDirectionalMoviePlan.Prepared
