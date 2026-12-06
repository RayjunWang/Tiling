import Theorems.RectangleTilingsPreparedExternalOrdinaryBirth
import Theorems.RectangleTilingsAttachedRawCapBankAtlas
import Theorems.RectangleTilingsActualAttachedCapClearance
import Theorems.RectangleTilingsActualPreparedHeldAtlas

/-! Compile the attached ordinary band with the literal cap arrays and
the original cap outlet footprints present throughout its birth. -/
set_option autoImplicit false
set_option maxHeartbeats 17500000
set_option maxRecDepth 17500
noncomputable section

namespace ContinuousRectangleTilings.ActualDirectionalMoviePlan.Prepared.CapEmission

open ProjectedArray LiteralCohortTags ScheduledMovieRealization
open scoped Classical

variable {P : Finset (Box 4)} {M : ℕ+} {movie : Fin 4}
  {U : ActualDirectionalMovieStartup P M movie} {K B0 : ℕ}
  {solver : ActualDirectionalHeldSolvers P M movie U.scale} {L : ActualDirectionalMoviePlan U solver.requests K B0}
  {ι : Type} [DecidableEq ι] {A : HalfOpenLatticeBox 4} {I : Finset ι}
  {B : ι → HalfOpenLatticeBox 4} {kind : ι → DirectionalHoleKind movie} {top : ℕ}
  {S : ScheduledDirectionalMovie P A I B movie M kind U.floor.bottom top L.ScheduledLength
    (L.machine.schedule.gap K) K (L.machine.schedule.maxWidth K B0) (L.machine.schedule.expansion B0) U.early.oldSide U.early.oldCount}
  {W : ScheduledMovieRealization S} {clearance size : ℕ}
  {V : L.Prepared W 0 clearance size} {T : UpperCapRecodingWindow S} {event : Fin (ActualOutsideMovieScalars.eventSlots K)}
  (E : V.CapEmission T (some event))

theorem exists_actual_attached_birth (hP : TwoAxisCondition P)
    (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ))
    (hRegistry : (exists_actualOrdinaryBirth_of_atlases_four hP movie).choose = U.registryMinimum)
    (hBank : (PriorBankStock.exists_uniform_ordinaryAtlas_from_prior_three hP movie).choose = U.bankMinimum)
    (c : Finset (PhysicalMovieEvent ι)) (hc : c ∈ S.clusters) (hFace : T.window.upper = (S.band c).lower)
    (helper : E.Key → Fin 3)
    (hCutoff : (exists_rawCapOrdinaryAtlas_four hP movie).choose ≤ (M : ℕ))
    (hRod : ∀ p, StationaryUnaryRod (projectedLatticeBox A movie) (E.source p)
      (exists_rawCapOrdinaryAtlas_four hP movie).choose U.machine.rawBound (exists_rawCapOrdinaryAtlas_four hP movie).choose)
    (hHelp : ∀ p, 4 * (L.ordinary.mesh : ℤ) ≤ (E.source p).footprint.lower (helper p) - (projectedLatticeBox A movie).lower (helper p) ∧
      4 * (L.ordinary.mesh : ℤ) ≤ (projectedLatticeBox A movie).upper (helper p) - (E.source p).footprint.upper (helper p))
    (hPair : Pairwise fun p q => (E.source p).footprint.SeparatedBy (E.source q).footprint (1 + 8 * (L.ordinary.mesh : ℤ)))
    (hMacro : ∀ p j, (E.source p).footprint.SeparatedBy (V.macroBank.box ((), j)) (1 + 4 * (L.ordinary.mesh : ℤ)))
    (hHeldSpace : 1 + 4 * L.ordinary.mesh + (max L.capHeldGap L.ordinary.mesh + L.ordinary.mesh) ≤ L.cap.space) :
    let base := projectedLatticeBox A movie
    let birthBand := S.band c
    let regular := regularPhysicalMovieBandInventory I B movie kind birthBand
    let len (p : ι) := ((B p).upper movie - (B p).lower movie).toNat
    let level (p : ι) := birthBand.lower + birthBand.upper - ((B p).lower movie + (len p : ℤ))
    let run := ↥(W.eventAssignedRuns c)
    let slots := ForwardBankSlot (L := L)
    let stored := ↥E.initialArray.carriers
    let actual := fun p : stored => (arrayFootprint movie (E.initialArray.atom p.val) U.scale).finsetCells
    let capLanes := (Finset.univ : Finset E.Key).biUnion (fun p => (E.source p).footprint.finsetCells)
    ∃ boxes : (run ⊕ (stored ⊕ (E.Key ⊕ slots))) → HalfOpenLatticeBox 3,
    ∃ birth : ActualOrdinaryBirth P M movie base birthBand true V.grid.room event L.ordinary.mesh U.scale
      L.ordinary.arrayGap U.ordinaryWidth (4 * L.D.ordinary.maxPorts * max (2 * L.D.ordinaryBound) 2)
      L.D.ordinary.arrayBound (2 * L.D.ordinary.maxPorts) L.D.ordinary.reserve L.stationGuard L.D.ordinary.guard
      W.wrappedPhysical (E.initialArray.footprintSupport ∪ capLanes) boxes
      (parkedBandPorts regular birthBand.lower birthBand.width level len) (fun p => projectedLatticeBox (B p) movie),
    (∀ p (q : slots), (birth.sources.footprint p).SeparatedBy (V.bank.box q.val) (L.stationGuard : ℤ)) ∧
    (∀ p q, (birth.sources.footprint p).SeparatedBy (E.source q).footprint (L.stationGuard : ℤ)) ∧
    (∀ p (q : stored), (birth.sources.footprint p).SeparatedBy (arrayFootprint movie (E.initialArray.atom q.val) U.scale) (L.stationGuard : ℤ)) ∧
    (∀ p (q : run), (birth.sources.footprint p).SeparatedBy (W.eventRunBase q.val) (L.stationGuard : ℤ)) := by
  intro base birthBand regular len level run slots stored actual capLanes
  let near := L.ordinary.physicalNativeGap (L.machine.schedule.maxWidth K B0) L.stationWidth L.stationCount
  let grow := L.ordinary.registryGrowth U.registryMinimum L.runExpansion
  let native : (↥regular ⊕ run) → HalfOpenLatticeBox 3 :=
    Sum.elim (fun p => projectedLatticeBox (B p.val) movie) (fun p => W.eventRunBase p.val)
  let common := max near (1 + grow)
  have hRawClear (q : ↥regular ⊕ run) (p : E.Key) :
      (native q).SeparatedBy (E.source p).footprint ((common : ℤ) + 4 * (L.ordinary.mesh : ℤ)) := by
    have hCommon : common + 4 * L.ordinary.mesh ≤ L.cap.space := by
      dsimp only [common]
      rcases le_total near (1 + grow) with h | h
      · rw [max_eq_right h]
        exact L.cap_run_atlas_gap
      · rw [max_eq_left h]
        exact L.cap_native_gap
    have he : ((common : ℤ) + 4 * (L.ordinary.mesh : ℤ)) ≤ L.cap.space := by exact_mod_cast hCommon
    cases q with
    | inl q =>
      obtain ⟨hq, hn⟩ := (mem_regularPhysicalMovieBandInventory I B movie kind birthBand q.val).mp q.property
      have h := E.clears_attached_band c hc hFace p q.val ((mem_physicalMovieBandInventory I B movie (S.band c) q.val).mpr hq)
      rw [W.physicalBox_eq_native q.val hn] at h
      exact (h.symm).lower_gap he
    | inr q => exact (E.clears_attached_run c hc hFace p q).symm.lower_gap he
  obtain ⟨bankAtlas, hRawNest, hFine, hGrow, hBankNative, hBankRead⟩ :=
    exists_attached_raw_bank_atlas hP hM V hBank E.source helper native (common : ℤ)
      hCutoff hRod hHelp hPair hRawClear hMacro
  obtain ⟨storedAtlas, hStoreRead, hStoreNest, _, hStoreAvoid⟩ :=
    V.capHeldAtlas_of_arrays (upperCapEndpointTag M (ActualOutsideMovieScalars.eventSlots K) top)
      E.initialArray E.held E.heldPair
  have hStoreBank (p : stored) (q : E.Key ⊕ slots) : (storedAtlas.box p).SeparatedBy (bankAtlas.box q) 1 := by
    cases q with
    | inl q =>
      have hCap := E.sourceHeld q p.val p.property
      have hCap' : (E.source q).footprint.SeparatedBy (arrayFootprint movie (E.initialArray.atom p.val) U.scale)
          ((1 + 4 * L.ordinary.mesh + (max L.capHeldGap L.ordinary.mesh + L.ordinary.mesh) : ℕ) : ℤ) :=
        hCap.lower_gap (Int.ofNat_le.mpr hHeldSpace)
      have h := hStoreAvoid p (E.source q).footprint (1 + 4 * L.ordinary.mesh) hCap'
      exact (HalfOpenLatticeBox.SeparatedBy.of_bounded_expansions (budgetB := 4 * (L.ordinary.mesh : ℤ))
        (budgetC := 0) (E := bankAtlas.box (.inl q)) (F := storedAtlas.box p) (margin := 1)
        (by simpa using h) (hGrow q) (fun j => by simp)).symm
    | inr q =>
      rw [hFine]
      have h := W.bankFootprint_separated_machine V.bank (Finset.mem_product.mp q.property).1 (V.bank.box q.val)
        (fun j => ⟨le_rfl, (V.bank.nested q.val (Finset.mem_product.mp q.property).1 j).2.1, le_rfl⟩)
      have hPositive : 1 ≤ L.machine.spatial.bankGap := (Nat.le_add_left 1 _).trans L.cap_bank_gap
      exact (h.mono_endpoints (fun j => ⟨(hStoreNest p j).1, (hStoreNest p j).2.2⟩)).lower_gap
        (by exact_mod_cast hPositive)
  have hRunBank (p : run) (q : E.Key ⊕ slots) : (W.eventRunBase p.val).SeparatedBy (bankAtlas.box q) (1 + (grow : ℤ)) := by
    cases q with
    | inl q => exact (hBankNative (.inr p) q).lower_gap (by exact_mod_cast le_max_right near (1 + grow))
    | inr q =>
      have hRaw : W.eventRunBase p.val = projectedLatticeBox (W.physicalBox p.val.val) movie := by rw [W.physicalBox_eq_run]; rfl
      rw [hRaw, hFine]
      exact ((V.bank.clears_obstacles q.val (Finset.mem_product.mp q.property).1 (.inl p.val.val)
        (Finset.inl_mem_disjSum.mpr p.val.property.1)).symm).lower_gap
        (by exact_mod_cast (le_max_left _ _).trans L.registry_bank_gap)
  have hNativeBank (p : ι) (hp : p ∈ regular) (q : E.Key ⊕ slots) :
      (projectedLatticeBox (B p) movie).SeparatedBy (bankAtlas.box q) (near : ℤ) := by
    cases q with
    | inl q => exact (hBankNative (.inl ⟨p, hp⟩) q).lower_gap (Int.ofNat_le.mpr (le_max_left _ _))
    | inr q =>
      obtain ⟨hpI, hn⟩ := (mem_regularPhysicalMovieBandInventory I B movie kind birthBand p).mp hp
      rw [hFine]
      have h := V.bank.clears_obstacles q.val (Finset.mem_product.mp q.property).1 (.inl p)
        (Finset.inl_mem_disjSum.mpr hpI.1)
      change (V.bank.box q.val).SeparatedBy (projectedLatticeBox (W.physicalBox p) movie) _ at h
      rw [W.physicalBox_eq_native p hn] at h
      exact h.symm.lower_gap (Int.ofNat_le.mpr ((le_max_right _ _).trans L.registry_bank_gap))
  have hSlots : Fintype.card slots = 3 * (L.D.sizing solver.requests K).bankCount U.early K := by
    dsimp only [slots, ForwardBankSlot]
    rw [Fintype.card_coe]
    change ((Finset.univ : Finset L.BankKey) ×ˢ (Finset.univ : Finset (Fin 3))).card = _
    rw [Finset.card_product, Finset.card_univ, Finset.card_univ, Fintype.card_fin,
      (L.D.sizing solver.requests K).bankCount_exact U.early K, Nat.mul_comm]
  have hStoredCount : Fintype.card stored ≤ (L.D.sizing solver.requests K).arrayCount K := by
    dsimp only [stored]
    rw [Fintype.card_coe]
    exact E.output.array_count.trans ((le_max_right _ _).trans (Nat.le_add_right _ _))
  have hRawCount : Fintype.card E.Key ≤ L.D.capPorts := by
    simp only [CapEmission.Key, Fintype.card_fin]
    exact E.output.ports.count_le
  have hCount : I.card + Fintype.card stored + Fintype.card (E.Key ⊕ slots) ≤ L.stationCount := by
    rw [Fintype.card_sum]
    have h := L.atlas_inventory_bound_with_rawCap V.card_le hStoredCount (Nat.zero_le _) hSlots.le hRawCount
    omega
  obtain ⟨boxes, birth, _, _, hBankClear, hStoredClear, hRunClear⟩ := V.exists_actualOrdinaryBirth_with_externalBank hP hM hRegistry
    c hc true event E.initialArray Finset.univ E.source actual (fun _ => 0) (rawCapBankOccupancy E.source)
    (Sum.elim (fun p => (E.source p).normal) (fun s : slots => s.val.2)) Sum.inl storedAtlas bankAtlas
    hStoreNest hStoreBank hRunBank hNativeBank hStoreRead hBankRead (fun _ _ => rfl) (Sum.inl_injective.injOn) hCount
  refine ⟨boxes, birth, fun p q => hFine q ▸ hBankClear p (.inr q), ?_, ?_, hRunClear⟩
  · exact fun p q => ((hBankClear p (.inl q)).symm.mono_endpoints (fun j => ⟨(hRawNest q j).1, (hRawNest q j).2.2⟩)).symm
  · intro p q
    have hNest : (arrayFootprint movie (E.initialArray.atom q.val) U.scale).IsNestedIn (storedAtlas.box q) := by
      apply HalfOpenLatticeBox.isNestedIn_of_positive_cells_subset
      · intro j
        apply sub_pos.mp
        rw [arrayFootprint_width]
        exact Int.natCast_pos.mpr (Nat.mul_pos U.scale_pos (deleteAxisBox movie (E.initialArray.atom q.val).tile.val j).pos)
      · exact storedAtlas.contains q
    exact ((hStoredClear p q).symm.mono_endpoints (fun j => ⟨(hNest j).1, (hNest j).2.2⟩)).symm

end ContinuousRectangleTilings.ActualDirectionalMoviePlan.Prepared.CapEmission
