import Theorems.RectangleTilingsActualOutsideMachineData

/-! Run the counted machine, its two collars, and the centre collector on
the two completed causal outside worlds and the actual run clips. -/

set_option autoImplicit false
set_option maxHeartbeats 40000000
set_option maxRecDepth 18000
noncomputable section

namespace ContinuousRectangleTilings.ActualMovieMachinePlan

open ProjectedArray StraightMovieBridge
open ScheduledMovieRealization (bankObstacleKeys)
open scoped Classical BigOperators

theorem finish_from_actualOutside
    {P : Finset (Box 4)} {M mesh : ℕ+} {movie : Fin 4}
    {floor : MovieEarlyFloors} {early : MovieEarlySizes M floor}
    {E : ActualMachineEarlyScalars} {F : ActualOutsideMovieScalars} {rooms : ActualOutsideRoomFloors}
    {K B0 scale cutoff capMinimum a baseMinimum requestedSpace additionalGap : ℕ}
    {kb oldFat oldClear : Fin 3 → ℕ}
    (plan : ActualMovieMachinePlan P M mesh movie early E F rooms
      K B0 scale cutoff capMinimum a baseMinimum requestedSpace additionalGap kb oldFat oldClear)
    {ι α β τ : Type} [DecidableEq ι] {A : HalfOpenLatticeBox 4}
    {I : Finset ι} {B : ι → HalfOpenLatticeBox 4}
    {kind : ι → DirectionalHoleKind movie}
    {bottom top scheduleGap countBound maxWidth expansion oldA oldK : ℕ}
    {S : ScheduledDirectionalMovie P A I B movie M kind bottom top
      (E.stageHeight + plan.clock.middle + E.stageHeight) scheduleGap countBound maxWidth expansion oldA oldK}
    (W : ScheduledMovieRealization S)
    (G : SharedMovieEndpointGrid M (ActualOutsideMovieScalars.eventSlots K) (projectedLatticeBox A movie)
      I (fun p => projectedLatticeBox (W.physicalBox p) movie) plan.side plan.width plan.depth
      (rooms.roomMarginNeed plan.arrayGap) plan.spatial.outerMargin plan.spatial.reserveGap)
    {phase : Site 3} {keys : Finset τ}
    (bank : PreselectedTransverseLanes mesh phase (projectedLatticeBox A movie) keys
      (bankObstacleKeys I) (W.bankObstacle G.machine)
      plan.spatial.bankSide plan.spatial.bankGap plan.spatial.bankMargin)
    (T : MachineRecodingTiming M S.time.lo E.stageHeight plan.clock.middle plan.clock.collar plan.clock.center)
    (C : LiteralMovieChronology T.left.upper T.right.lower M)
    (JL : Finset α) (JR : Finset β)
    (outs : ActualOutsideMachineData W G bank T C scale plan.arrayGap (F.arrayCount K) (F.bankCount early K)
      cutoff E.terminalWidth E.phasePad E.rawBound plan.budget.numerics.sourceGuard
      E.rodMinimum E.clearance E.exteriorMinimum JL JR)
    (runs : ActualRunClipReadback W)
    (hP : TwoAxisCondition P) (hM : ∀ Q ∈ P, ∀ j, (Q j : ℕ) ∣ (M : ℕ))
    (hBottom : (M : ℕ) ∣ bottom) (hH : (M : ℕ) ∣ E.stageHeight) (hHPos : 0 < E.stageHeight)
    (hCard : I.card ≤ K) (hExpansion : W.expansion ≤ plan.schedule.expansion B0)
    (hAmbient : ∀ j, (plan.ambient : ℤ) ≤
      (projectedLatticeBox A movie).upper j - (projectedLatticeBox A movie).lower j)
    {g0 Gclose : ℕ}
    (hClearance : plan.schedule.clearanceFloor ≤ Gclose)
    (hGeom : ∀ p ∈ I, DirectionalHoleAdmissible A (B p) movie M g0 B0 Gclose (kind p))
    (hSep : (I : Set ι).Pairwise fun p q => (B p).SeparatedBy (B q) (Gclose : ℤ))
    (hZero : finiteRegionCharge P (A.finsetCells \ W.rawPhysical) = 0)
    (hPhysical : max E.minimumPhysical (max E.exteriorMinimum plan.budget.spineMinimum) ≤ g0)
    (hTrack : max E.minimumPhysical plan.budget.spineMinimum ≤ scale)
    (hFloor : max cutoff E.terminalWidth ≤ E.aperture)
    (hRaw : E.aperture + (M : ℕ) ≤ E.rawBound)
    (hTerminal : E.terminalWidth + (M : ℕ) ≤ E.rawBound)
    (hSource : max E.rodMinimum E.minimumPort ≤ E.aperture)
    (hPortGuard : E.separation ≤ E.originalGuard)
    (hTransverse : E.transverse ≤ E.aperture)
    (hNeeds : ∀ j, E.collarNeeds j ≤ E.slotNeed)
    (hExteriorShort : E.exteriorMinimum ≤ max cutoff E.terminalWidth)
    (hExteriorWall : E.exteriorMinimum ≤ max cutoff (E.phasePad + (M : ℕ)))
    (hExteriorGuard : E.exteriorMinimum ≤ plan.budget.numerics.sourceGuard)
    (hCount : C.count = 3 * (M : ℕ))
    (hClock : ∀ k < C.count,
      max plan.budget.numerics.movieMinimum (E.terminalWidth + (M : ℕ)) ≤ (C.cell k).width) :
    FiniteRegionTiling P (A.finsetCells \ W.rawPhysical) := by
  let base := projectedLatticeBox A movie
  let guard := plan.budget.numerics.sourceGuard
  let bm := ((M : ℕ) + 1) * plan.width + plan.depth
  have hClear := plan.scheduleClearance.trans hClearance
  have hSpace : ∀ j, (plan.spatial.ambient : ℤ) ≤ base.upper j - base.lower j :=
    fun j => (Int.ofNat_le.mpr plan.ambientGeometry).trans (hAmbient j)
  have hFaceSpace : ∀ j, (plan.faceRoom : ℤ) ≤ base.upper j - base.lower j :=
    fun j => (Int.ofNat_le.mpr plan.ambientFace).trans (hAmbient j)
  have hMesh := ActualMachineGridBankScalars.choose_mesh_bounds M mesh E plan.collars rooms B0
    plan.width plan.depth plan.exteriorFat plan.exteriorClearance guard plan.budget.numerics.ambientMinimum
  have hBank := ActualMachineGridBankScalars.choose_bank_bounds M mesh E plan.collars rooms B0
    plan.width plan.depth plan.exteriorFat plan.exteriorClearance guard plan.budget.numerics.ambientMinimum
  have hOutside := ActualMachineGridBankScalars.choose_ambient_bounds M mesh E plan.collars rooms B0
    plan.width plan.depth plan.exteriorFat plan.exteriorClearance guard plan.budget.numerics.ambientMinimum
  have hCollar := ActualMachineGridBankScalars.choose_collar_bounds M mesh E plan.collars rooms B0
    plan.width plan.depth plan.exteriorFat plan.exteriorClearance guard plan.budget.numerics.ambientMinimum
  rw [← plan.spatial_eq] at hMesh hBank hOutside hCollar
  obtain ⟨hMeshMin, hMeshPer, hMeshFat, hReach, hReachFat, hGrow, hBound, hBoundRaw⟩ := hMesh
  obtain ⟨_, _, _, _, hReserveGap, hReserveGrow, hReserveMesh, hCenterGap, hCollarGap,
    hMeshBank, hCenterMargin, hCollarPark, hMeshWall, hCenterWall, hCollarWall⟩ := hBank
  obtain ⟨_, hCenterAmbient, hCenterRoom, hExteriorAmbient, hOldAmbient, hGrowAmbient, _,
    hCenterClear, hExteriorClear, hMeshClear⟩ := hOutside
  obtain ⟨hCollarHeight, hCollarWidth, hCollarClear⟩ := hCollar
  have hCenterBank := hCenterGap.trans hReserveGap
  have hCollarBank := hCollarGap.trans (Int.ofNat_le.mpr hReserveGap)
  have hMachineMin (j : Fin 3) : (rooms.machineNeed M E plan.collars scale plan.arrayGap
      plan.arrayRoom plan.trackCount : ℤ) ≤ G.machine.upper j - G.machine.lower j := by
    by_cases hj : j = (2 : Fin 3)
    · subst j
      rw [G.depthSize]
      exact Int.ofNat_le.mpr plan.depthLarge
    · rw [G.lateralSize j hj, add_sub_cancel_left]
      have hw := Nat.le_mul_of_pos_left plan.width (Nat.succ_pos (M : ℕ))
      exact_mod_cast plan.widthLarge.trans hw
  have hRoomFloor : plan.arrayRoom ≤ rooms.machineNeed M E plan.collars scale plan.arrayGap plan.arrayRoom plan.trackCount :=
    (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hCollarFloor : plan.collars.roomFloor ≤ rooms.machineNeed M E plan.collars scale plan.arrayGap plan.arrayRoom plan.trackCount :=
    (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
  have hPackFloor : footprintPackingWidth (M : ℕ) scale plan.arrayGap plan.trackCount ≤
      rooms.machineNeed M E plan.collars scale plan.arrayGap plan.arrayRoom plan.trackCount :=
    (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
  have hExteriorFloor : E.exteriorMinimum ≤ rooms.machineNeed M E plan.collars scale plan.arrayGap plan.arrayRoom plan.trackCount :=
    (le_max_left _ _).trans (le_max_right _ _)
  have hLength : 0 < E.stageHeight + plan.clock.middle + E.stageHeight := by omega
  have hActive : S.time.active.card + plan.trackCount ≤ K + plan.trackCount :=
    Nat.add_le_add_right ((Finset.card_le_card S.time.active_subset).trans hCard) _
  have hMinPhysical : E.minimumPhysical ≤ g0 := (le_max_left _ _).trans hPhysical
  have hMinExterior : E.exteriorMinimum ≤ g0 := (le_max_left _ _).trans ((le_max_right _ _).trans hPhysical)
  have hMinSpine : plan.budget.spineMinimum ≤ g0 := (le_max_right _ _).trans ((le_max_right _ _).trans hPhysical)
  have hNativeSep (p : ι) (hp : p ∈ S.time.active) :
      G.machine.SeparatedBy (projectedLatticeBox (B p) movie) (plan.spatial.reserveGap : ℤ) := by
    simpa only [W.physicalBox_eq_native p (S.time.active_nonrun p hp)] using
      G.originalAvoid p (S.time.active_subset hp)
  have hNativeGrid (p : ι) (hp : p ∈ S.time.active) :
      ∃ q ∈ I, projectedLatticeBox (W.physicalBox q) movie = projectedLatticeBox (B p) movie :=
    ⟨p, S.time.active_subset hp, by rw [W.physicalBox_eq_native p (S.time.active_nonrun p hp)]⟩
  have hRawPair : (I : Set ι).PairwiseDisjoint (fun p => (B p).finsetCells) :=
    fun p hp q hq hn => (hSep hp hq hn).disjoint_finsetCells (Int.natCast_nonneg _)
  let srcKeys := JL.disjSum JR
  let parked := continuingLaneClip outs.parkedL outs.parkedR
  have hCatalogue := bank.collector_spatialCatalogue_of_nested srcKeys outs.address parked cutoff
    E.terminalWidth E.phasePad E.rawBound E.rawBound guard hCenterBank hCenterMargin
    outs.key_mem outs.parked_in_bank outs.parked_geometry
  have hParkBetween (p : α) (hp : p ∈ JL) (q : β) (hq : q ∈ JR) :
      Disjoint (outs.parkedL p).outgoing.footprint.finsetCells (outs.parkedR q).outgoing.footprint.finsetCells :=
    (hCatalogue.pair (Finset.inl_mem_disjSum.mpr hp) (Finset.inr_mem_disjSum.mpr hq)
      Sum.inl_ne_inr).disjoint_finsetCells (Int.natCast_nonneg _)
  let original := Sum.elim outs.originalL outs.originalR
  let terminal := Sum.elim outs.parkedL outs.parkedR
  let bridges := Sum.elim original terminal
  let bridgeKeys := srcKeys.disjSum srcKeys
  have hUnion : (bridgeKeys.biUnion fun p => (bridges p).cells) =
      (JL.biUnion fun p => (outs.originalL p).cells ∪ (outs.parkedL p).cells) ∪
      (JR.biUnion fun p => (outs.originalR p).cells ∪ (outs.parkedR p).cells) :=
    (source_and_parked_biUnion srcKeys original terminal).trans
      (source_and_parked_sides_biUnion JL JR outs.originalL outs.parkedL outs.originalR outs.parkedR)
  have hPair := ScheduledMovieRealization.outside_channel_pairing T C JL outs.originalL outs.parkedL JR
    outs.originalR outs.parkedR hCount outs.terminalL outs.terminalR (fun p hp => (outs.early p hp).1)
    (fun p hp => (outs.late p hp).1) hParkBetween outs.pairL outs.pairR
  have hBridgePair := source_and_parked_pairwise srcKeys original terminal hPair (by
    rintro (p | p) hp
    · exact outs.internalL p (Finset.inl_mem_disjSum.mp hp)
    · exact outs.internalR p (Finset.inr_mem_disjSum.mp hp))
  have hBridgeIn (p : (α ⊕ β) ⊕ (α ⊕ β)) (hp : p ∈ bridgeKeys) :
      (bridges p).outgoing.footprint.finsetCells ⊆ base.finsetCells := by
    rcases p with (p | p)
    · have h := Finset.inl_mem_disjSum.mp hp
      rcases p with (p | p)
      · exact outs.original_baseL p (Finset.inl_mem_disjSum.mp h)
      · exact outs.original_baseR p (Finset.inr_mem_disjSum.mp h)
    · have h := Finset.inr_mem_disjSum.mp hp
      rcases p with (p | p)
      · exact (hCatalogue.nested (.inl p) h).finsetCells_subset
      · exact (hCatalogue.nested (.inr p) h).finsetCells_subset
  obtain ⟨hStageL, hStageR⟩ := W.positive_outside_with_both_channel_families outs.left outs.right T C JL
    outs.originalL outs.parkedL JR outs.originalR outs.parkedR hCount outs.terminalL outs.terminalR
    (fun p hp => (outs.early p hp).1) (fun p hp => (outs.late p hp).1) outs.stageL outs.stageR
  obtain ⟨X, hMachine, _⟩ := plan.buildMachine W outs.left outs.right _ I _ _ _ _ _ _ _ G
    outs.leftPlace outs.rightPlace bridgeKeys bridges runs.clips runs.original plan.clock.middlePeriod
    plan.clock.middleLarge hBottom outs.leftCount outs.rightCount hRawPair hZero
    (hUnion.symm ▸ hStageL) (hUnion.symm ▸ hStageR) (hUnion.symm ▸ outs.owned) runs.cover hBridgeIn
    runs.nested hBridgePair runs.separated plan.widthPos plan.widthPeriod
    (fun j => (Int.ofNat_le.mpr hRoomFloor).trans (hMachineMin j))
    (hRoomFloor.trans plan.widthLarge) (hPackFloor.trans plan.widthLarge) (hPackFloor.trans plan.depthLarge) (le_max_right _ _)
  let registry := (bankObstacleKeys I).disjSum srcKeys
  let obstacle := Sum.elim (W.bankObstacle G.machine) (fun p => (parked p).footprint)
  have hRegCount : registry.card ≤ K + 1 + F.bankCount early K := by
    have hc : srcKeys.card ≤ F.bankCount early K := by
      simpa only [srcKeys, Finset.card_disjSum] using outs.sourceCount_le
    simpa only [registry, bankObstacleKeys, Finset.card_disjSum, Finset.card_singleton] using
      Nat.add_le_add (Nat.add_le_add_right hCard 1) hc
  let obsBound := max (max B0 (plan.schedule.expansion B0)) (max bm E.rawBound)
  have hRegShort (p : (ι ⊕ Unit) ⊕ (α ⊕ β)) (hp : p ∈ registry) :
      ∃ n : Fin 3, ∀ j ≠ n, (obstacle p).upper j - (obstacle p).lower j ≤ (obsBound : ℤ) := by
    rcases p with ((p | p) | p)
    · obtain ⟨n, hn⟩ := W.physicalBox_projected_short hGeom p
        (Finset.inl_mem_disjSum.mp (Finset.inl_mem_disjSum.mp hp))
      exact ⟨n, fun j hj => (hn j hj).trans
        (Int.ofNat_le.mpr ((max_le_max (le_refl B0) hExpansion).trans (le_max_left _ _)))⟩
    · exact ⟨0, fun j _ => (G.machine_width_bound j).trans (Int.ofNat_le.mpr
        ((max_le (Nat.le_add_right _ _) (Nat.le_add_left _ _)).trans
          ((le_max_left _ _).trans (le_max_right _ _))))⟩
    · exact ⟨(parked p).normal, fun j hj => (hCatalogue.short_widths p (Finset.inr_mem_disjSum.mp hp) j hj).2.trans
        (Int.ofNat_le.mpr ((min_le_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))))⟩
  have hOuterPos : 0 < plan.spatial.outerMargin := plan.budget.numerics.source_positive.trans_le hCenterWall
  obtain ⟨SL, SR, parking, L, R, hFaceL, hFaceR, hNewL, hNewR, hLinkL, hLinkR⟩ :=
    plan.buildFaces G X T C registry obstacle plan.trackSpace plan.trackCount (E.originalGuard : ℤ)
      hTransverse hRaw hOuterPos plan.clock.portsFit plan.clock.collarPeriod hFaceSpace hRegCount
      hRegShort hMachine hCount (fun k hk => (le_max_right _ _).trans (hClock k hk))
  obtain ⟨hSupportL, hExteriorL, hSupportR, hExteriorR⟩ :=
    plan.solveExterior W g0 Gclose I _ _ _ _ _ _ _ _ G JL outs.parkedL JR outs.parkedR bank outs.address
      plan.spatial.exteriorMesh plan.spatial.reach plan.spatial.bound hLength hCard
      (by have h := outs.sourceCount_le; omega) (by have h := outs.sourceCount_le; omega)
      hGeom hSep hZero hMinExterior (hExteriorClear.trans hClear) (hMeshClear.trans hClear) hMeshMin hMeshPer
      hReach hReachFat hMeshFat
      (fun j => (by exact_mod_cast hExteriorAmbient : 2 * (plan.spatial.reach : ℤ) +
        4 * (plan.spatial.exteriorMesh : ℤ) + (plan.exteriorFat : ℤ) ≤ (plan.spatial.ambient : ℤ)).trans (hSpace j))
      (fun j => (by exact_mod_cast hOldAmbient : (B0 : ℤ) + 8 * (plan.spatial.exteriorMesh : ℤ) <
        (plan.spatial.ambient : ℤ)).trans_le (hSpace j))
      (fun j => (Int.ofNat_lt.mpr (hGrow ▸ hGrowAmbient)).trans_le (hSpace j))
      (hExteriorFloor.trans plan.widthLarge) (hExteriorFloor.trans plan.depthLarge) hMeshWall
      ((Nat.le_add_right _ _).trans hBound) ((Nat.le_add_left _ _).trans hBound)
      (hGrow ▸ hReserveGrow) (hGrow ▸ hReserveMesh) hReserveGap hMeshBank
      hNativeGrid outs.key_mem outs.parked_in_bank hCatalogue hExteriorShort
      ((min_le_left _ _).trans hBoundRaw) hExteriorGuard hExteriorWall outs.normal_width
  have hSources := F.collectorSourceCount_bounds early K plan.exportBound JL.card JR.card SL.count SR.count
    outs.sourceCount_le SL.count_le SR.count_le
  obtain ⟨hCollarL, hCollarR⟩ := plan.solveCollars W G X T C JL outs.parkedL JR outs.parkedR bank outs.address
    SL SR parking L R phase g0 B0 Gclose E.aperture plan.exportBound plan.trackSpace (E.originalGuard : ℤ)
    (fun hp => by obtain ⟨short, _, hX, hY⟩ := hLinkL hp; exact ⟨short, hX, hY⟩)
    (fun hp => by obtain ⟨short, _, hX, hY⟩ := hLinkR hp; exact ⟨short, hX, hY⟩)
    plan.clock.collarPeriod plan.clock.collarLarge hLength hGeom hSep hZero hMachine hFaceL hFaceR
    plan.zeroPortGap (fun j => (Int.ofNat_le.mpr hCollarFloor).trans (hMachineMin j))
    hCollarWall (fun p hp => (hNativeSep p hp).lower_gap hCollarGap)
    plan.collarSpace hCollarBank (Int.ofNat_le.mpr hPortGuard) (hCollarClear.trans (Int.ofNat_le.mpr hClear))
    hMinPhysical ((le_max_left _ _).trans hTrack) (le_max_left _ _) (le_max_right _ _) hActive
    hSource hRaw hRaw hCollarPark hCollarBank (by omega) (by omega)
    outs.key_mem outs.parked_in_bank outs.parked_rod outs.normal_contact hNeeds
    (fun j => hCollarHeight.trans (hSpace j)) (fun j => hCollarWidth.trans (hSpace j))
    hSupportL hSupportR hExteriorL hExteriorR
  have hCutToGuard : cutoff ≤ guard := (Nat.le_add_right _ _).trans plan.budget.numerics.source_far
  have hPadToGuard : E.phasePad + (M : ℕ) ≤ guard := by
    have hShort := plan.budget.numerics.source_short_wall
    rw [plan.budget.numerics.loss_eq, middleCollectorLoss] at hShort
    omega
  have hOuter : max cutoff (max (E.phasePad + (M : ℕ)) guard) ≤ plan.spatial.outerMargin :=
    (max_le hCutToGuard (max_le hPadToGuard (le_refl guard))).trans hCenterWall
  have hFullRoom (j : Fin 3) : ((max (((M : ℕ) + 1) * plan.width) plan.depth + guard + guard : ℕ) : ℤ) ≤
      base.upper j - base.lower j := by
    have hb : max (((M : ℕ) + 1) * plan.width) plan.depth ≤ bm :=
      max_le (Nat.le_add_right _ _) (Nat.le_add_left _ _)
    have hc : bm + 2 * guard ≤ plan.spatial.ambient := hCenterRoom
    exact (Int.ofNat_le.mpr (show max (((M : ℕ) + 1) * plan.width) plan.depth + guard + guard ≤
      plan.spatial.ambient by omega)).trans (hSpace j)
  exact W.finish_banked_machine_with_outside_sources G X T C JL outs.originalL outs.parkedL JR outs.originalR
    outs.parkedR outs.sourceL outs.sourceR bank outs.address outs.key_mem outs.parked_in_bank
    SL SR parking L R plan.budget hP hM hBottom hH plan.clock.middlePeriod hHPos hGeom hSep hZero
    hMachine hFaceL hFaceR (Int.natCast_nonneg _) hCenterBank hCenterMargin hCenterBank hCenterMargin hOuter
    hFloor (le_min hRaw hRaw) (le_min hRaw hRaw) (fun p hp => (hNativeSep p hp).lower_gap (Int.ofNat_le.mpr hCenterGap))
    (hCenterClear.trans hClear) plan.centerSpace hMinSpine ((le_max_right _ _).trans hTrack)
    (le_max_left _ _) (le_max_right _ _) hActive outs.parked_geometry
    (fun j => (Int.ofNat_le.mpr hCenterAmbient).trans (hSpace j)) hFullRoom hCount
    (fun k hk => (le_max_left _ _).trans (hClock k hk)) hSources hTerminal
    outs.terminalL outs.terminalR outs.early outs.late hNewL hNewR outs.terminalWidthL outs.terminalWidthR
    outs.sourceChargeL outs.sourceChargeR outs.positiveL outs.positiveR outs.pairL outs.pairR outs.owned
    outs.stageL outs.stageR outs.totalChargeL outs.totalChargeR hSupportL hSupportR hExteriorL hExteriorR hCollarL hCollarR

end ContinuousRectangleTilings.ActualMovieMachinePlan