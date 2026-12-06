import Theorems.RectangleTilingsShoulderedCompileWallActualEventPayload
import Theorems.RectangleTilingsCompileGuardedActualEvent
import Theorems.RectangleTilingsGuardedEventHeldRoomCharge
import Theorems.RectangleTilingsGappedNativeProjectedExterior

/-! Compile the positive event while preserving the literal old atoms of whole protected rooms. -/
set_option autoImplicit false
set_option maxHeartbeats 8500000
set_option maxRecDepth 18000
noncomputable section

namespace ContinuousRectangleTilings.LiteralCohortTags

open ProjectedArray RectilinearNetworkSkeleton

/-- Compile the actual four-dimensional positive event. The projected
tiling is constructed from the shared coarse atlas and local positive
native receiver sites, after deriving its exact physical slice charge. -/
theorem exists_shoulderedCompileWallGuardedActualEvent_withHeldRooms_four {P : Finset (Box 4)} (hP : ContinuousRectangleTilings.TwoAxisCondition P)
    (movie : Fin 4) :
    ∃ Dq : ℕ, 0 < Dq ∧ ∀ (M : ℕ+) (_hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)),
    Dq ≤ (M : ℕ) → ∀ floor : ℕ, ∃ width : ℕ, 0 < width ∧ floor ≤ width ∧ ∀ (guard : ℤ), 0 ≤ guard →
    ∃ qMinimum : ℕ, 0 < qMinimum ∧
    ∃ minimum lower upper ordinaryTime ordinaryTransverse aperture : ℕ, ∃ (radius : ℤ) (need : ℕ → Fin 3 → ℕ),
      0 < minimum ∧ 0 < lower ∧ 0 < upper ∧ 0 < ordinaryTime ∧ 0 < ordinaryTransverse ∧ 0 < aperture ∧
      0 < radius ∧ 2 * radius + (M : ℤ) + 1 ≤ (ordinaryTransverse : ℤ) ∧
      (∀ clear j, aperture ≤ need clear j) ∧
      (∀ clear (j : Fin 3), j ≠ 0 → need clear j = aperture) ∧
      ∀ (scale K N nativeBound : ℕ), qMinimum ≤ scale →
      ∃ qFat qClear : ℕ, 0 < qFat ∧ 0 < qClear ∧
      ∀ packetGap receiverDepth chartFat : ℕ, qClear ≤ packetGap → qFat ≤ chartFat →
      ∀ {ι σ V E : Type} [Fintype σ] [Fintype V] [Fintype E] (S : Finset ι) (B : HalfOpenLatticeBox 3) (start : ℤ) (height : ℕ)
        (level : ι → ℤ) (len : ι → ℕ) (anchor : ι → Site 3) (side : ι → Fin 3 → Bool)
        (f L : ι → Fin 3 → ℕ) (stationaryBoxes : σ → HalfOpenLatticeBox 3)
        (stationaryActual : σ → Finset (Site 3))
        (bound clear collarMargin buffer arrayBound arrayGap arraySpace : ℕ),
      let top := start + (height : ℤ)
      let stationary := Finset.univ.biUnion stationaryActual
      let T := Cut S level len start top
      let D := ↥(startingCollarSlots S level len start top)
      let A (p : ι) := openCornerArenas (anchor p) (side p) (f p) (L p)
      let F (p : ι) := (A p).footprint.finsetCells
      let carrier (p : ι) := (A p).carrier.finsetCells
      let parked := (parkedBandPorts S start height level len).biUnion F ∪ stationary
      let physical := physicalBandPunctures S movie start height level len F ∪
        extrudedRegion movie start height stationary
      (∀ p ∈ S, 0 < len p ∧ level p < top ∧ start < level p + (len p : ℤ)) →
      (∀ p ∈ S, (A p).Partitions) →
      (S : Set ι).PairwiseDisjoint carrier →
      (∀ p ∈ S, carrier p ⊆ B.finsetCells) → stationary ⊆ B.finsetCells →
      (∀ p ∈ S, Disjoint (carrier p) stationary) →
      (∀ p ∈ S, ∀ j, f p j ≤ L p j ∧ (M : ℕ) ∣ L p j) →
      (∀ p ∈ S, 0 < len p → start < level p → level p < top →
        minimum ≤ f p 0 ∧ start + (minimum : ℤ) ≤ level p) →
      0 < scale → (M : ℕ) ∣ height → (guard : ℤ) ≤ clear →
      ∀ (C : D → StartingColumnCollar) (core : T → Finset (Site 3))
        (path : Slot S level len start top → Finset (Site 3)) (omitted : ↥S → Finset (Site 3))
        (room : T → HalfOpenLatticeBox 3)
        (R guardBoxes : ↥S → HalfOpenLatticeBox 3)
        (mesh : ℕ) (_hMesh : 0 < mesh) (layout : ProtectedNetworkLayout V E (mesh : ℤ))
        (q : Slot S level len start top → Site 3) (arrivalSide : Slot S level len start top → Bool)
        (remote : Slot S level len start top → V)
        (receive : ∀ p, ProjectedReceiverSite (deleteAxisPalette P movie) M scale K packetGap receiverDepth
          (R p) (omitted p)),
      let own := eventOwner S level len start top
      let tube (t : Slot S level len start top) := nativeWideLeadTube (R (own t)) mesh (q t) (arrivalSide t) false
      let lead (t : Slot S level len start top) := nativeWideLeadTube (R (own t)) mesh (q t) (arrivalSide t) true
      let late := layout.innerNetwork ∪ Finset.univ.biUnion (fun t => (lead t).finsetCells)
      let n := 2 * (Fintype.card ↥S + Fintype.card σ + Fintype.card V +
        (Fintype.card E + Fintype.card (Slot S level len start top)) + Fintype.card V) + 2
      let input (z : T) := (groups S level len start top z).biUnion
        (slotTrimmedInput S level len start top F carrier C)
      let arena (z : T) := input z ∪ core z
      let direct (t : D) := (C t).directBase
      ∀ (X : ∀ z : T, PhysicalCohortArrayPattern P M movie (input z) (room z) scale arrayGap
        (z.val - start).toNat arrayBound),
      let arrays (z : T) := (X z).region
      let Q := deleteAxisPalette P movie
      (∀ t, (C t).original.gTerminal = slotRawInput S level len start top F carrier t.val) →
      (∀ t, (C t).original.carrier.IsNestedIn B ∧ (C t).extensionWidth 0 = (C t).extensionWidth 1) →
      (∀ t j, max aperture collarMargin ≤ (C t).footprintWidth j) →
      (∀ t j, let w := (![ (C t).extensionWidth 0, (C t).collarWidth 0, (C t).collarWidth 1] : Fin 3 → ℕ) j
        need clear j ≤ w ∧ (M : ℕ) ∣ w ∧ (C t).footprintWidth j + w + collarMargin ≤ (C t).carrierWidth j) →
      (∀ z : T, start + (lower : ℤ) ≤ z.val ∧ z.val + (upper : ℤ) ≤ top) →
      (∀ z : T, Disjoint (input z) (core z)) →
      (∀ z : T, (room z).finsetCells ⊆ core z) →
      (∀ z, CohortCoreCover M minimum (core z)) →
      ∀ (H : ∀ z, ShoulderedUpperPrimitives P M movie B z.val (top - z.val).toNat buffer
        (2 * bound) radius arraySpace (arena z) (fun p => arrayFootprint movie ((X z).array p) scale)),
      (∀ z p, let j := (H z).normal p
        ((max buffer arraySpace : ℕ) : ℤ) ≤ ((H z).box p).lower j - B.lower j ∨
        ((max buffer arraySpace : ℕ) : ℤ) ≤ B.upper j - ((H z).box p).upper j) →
      (∀ d k, ((C d).collarWidth k : ℤ) + 2 * ((max buffer arraySpace : ℕ) : ℤ) ≤
        B.upper (StartingColumnCollar.normal k) - B.lower (StartingColumnCollar.normal k)) →
      buffer ≤ collarMargin →
      (∀ x : T ⊕ D, (Sum.elim arena direct x) ⊆ B.finsetCells \ parked) →
      Pairwise (fun x y : T ⊕ D => Disjoint (Sum.elim arena direct x) (Sum.elim arena direct y)) →
      Finset.univ.biUnion core = (Finset.univ.biUnion path) ∪ late →
      Finset.univ.biUnion omitted =
        ((S.biUnion fun p => (eventMode S level len start top p).nativeTerminals (anchor p) (side p) (f p) (L p)) ∪
          Finset.univ.biUnion path) ∪ Finset.univ.biUnion (fun t => (C t).directCore) →
      finiteRegionCharge Q (B.finsetCells \ parked) = 0 →
      (∀ z, finiteRegionCharge Q (cohortPrefixBase S level len start top F carrier z) = 0) →
      chartFat ≤ mesh → (∀ j, (chartFat : ℤ) ≤ B.upper j - B.lower j) →
      (∀ p j, IsCoarseAtlasCut B 0 mesh chartFat j ((R p).lower j) ∧
        IsCoarseAtlasCut B 0 mesh chartFat j ((R p).upper j)) →
      StationaryAtlasCuts B 0 mesh chartFat stationaryBoxes →
      (∀ p, (R p).IsNestedIn (guardBoxes p)) → (∀ p, (guardBoxes p).IsNestedIn B) →
      (∀ p, (stationaryBoxes p).IsNestedIn B) →
      (∀ p j, (R p).lower j < (R p).upper j) →
      (∀ p j, (stationaryBoxes p).lower j < (stationaryBoxes p).upper j) →
      (∀ p, ProjectedRodExterior.NonspanningTwo B (R p)) →
      (∀ p, ProjectedRodExterior.NonspanningTwo B (stationaryBoxes p)) →
      (Pairwise fun p r => (guardBoxes p).SeparatedBy (guardBoxes r) 1) →
      (Pairwise fun p r => (stationaryBoxes p).SeparatedBy (stationaryBoxes r) 1) →
      (∀ p r, (R p).SeparatedBy (stationaryBoxes r) 1) →
      (layout.arena ⊆ (⟨fun j => B.lower j + (chartFat : ℤ), fun j => B.upper j - (chartFat : ℤ)⟩ :
          HalfOpenLatticeBox 3).finsetCells) →
      (∀ v j, ((mesh : ℤ) ∣ (layout.room v).lower j) ∧ ((mesh : ℤ) ∣ (layout.room v).upper j) ∧
        ((mesh : ℤ) ∣ (layout.roomCore v).lower j) ∧ ((mesh : ℤ) ∣ (layout.roomCore v).upper j)) →
      (∀ e j, ((mesh : ℤ) ∣ (layout.corridorCore e).lower j) ∧ ((mesh : ℤ) ∣ (layout.corridorCore e).upper j)) →
      (∀ p, Disjoint layout.arena (paletteHalo (R p) 1).finsetCells) →
      (∀ p, Disjoint layout.arena (paletteHalo (stationaryBoxes p) 1).finsetCells) →
      (Pairwise fun v u => (layout.room v).SeparatedBy (layout.room u) (mesh : ℤ)) →
      (∀ t, (receive (own t)).axis = 2 ∧ (receive (own t)).side = arrivalSide t) →
      (∀ t, layout.room (remote t) = placedGridRoom mesh (q t) ∧ layout.roomCore (remote t) = placedGridCore mesh (q t)) →
      (∀ t j, j ≠ (2 : Fin 3) → (R (own t)).lower j ≤ (placedGridRoom mesh (q t)).lower j ∧
        (placedGridRoom mesh (q t)).upper j ≤ (R (own t)).upper j) →
      (∀ t, (mesh : ℤ) ≤ (nativeWideLeadEnds (R (own t)) mesh (q t) (arrivalSide t)).2 -
        (nativeWideLeadEnds (R (own t)) mesh (q t) (arrivalSide t)).1) →
      (∀ t, (tube t).IsNestedIn (guardBoxes (own t))) →
      (∀ t, Disjoint layout.arena (tube t).finsetCells) →
      (∀ t p, Disjoint (tube t).cells (stationaryBoxes p).cells) →
      (Pairwise fun t u => Disjoint (tube t).finsetCells (tube u).finsetCells) →
      (n * n) ^ 3 + 26 * Fintype.card V ≤ N → Fintype.card ↥S ≤ nativeBound →
      (∀ p, omitted p ⊆ (R p).finsetCells) →
      (Pairwise fun p r => (R p).SeparatedBy (R r) (2 * ((scale * M + packetGap : ℕ) : ℤ))) →
      (receiverDepth : ℤ) ≤ chartFat → (∀ p, (receive p).required < chartFat) →
      (∀ p, if (receive p).side then B.lower (receive p).axis < (R p).lower (receive p).axis
        else (R p).upper (receive p).axis < B.upper (receive p).axis) →
      (∀ p, stationaryActual p ⊆ (stationaryBoxes p).finsetCells) →
      (∀ p, FiniteRegionTiling Q ((stationaryBoxes p).finsetCells \ stationaryActual p)) →
      (∀ t (Q : HalfOpenLatticeBox 3), Q.finsetCells ⊆ direct t →
        (∀ j, Q.lower j < Q.upper j) →
        (if (C t).reflected 0 then Q.upper 0 + (clear : ℤ) ≤ (C t).original.footprint.lower 0
         else (C t).original.footprint.upper 0 + (clear : ℤ) ≤ Q.lower 0) →
        (∀ z, Disjoint (arena z) (Q.guardNeighborhood guard).finsetCells) ∧
        (∀ d ≠ t, Disjoint (direct d) (Q.guardNeighborhood guard).finsetCells)) →
      ∃ ports : Finset (Site 4), ∃ inventory : ArrayBoundary P movie scale,
        ∃ streams : LiteralMoviePorts M movie top (width + M) (Fintype.card (T ⊕ D) * max (2 * bound) 2) true ports,
        (∀ t j, j ≠ streams.normal t → (width : ℤ) ≤ (streams.box t).upper j - (streams.box t).lower j) ∧
        (Pairwise fun t u => (streams.footprint t).SeparatedBy (streams.footprint u) guard) ∧
        (∀ z j, (((X z).array j).tile, ((X z).array j).anchor) ∈ inventory.carriers ∧
          inventory.atom (((X z).array j).tile, ((X z).array j).anchor) = (X z).array j) ∧
        (∀ p ∈ inventory.carriers, ∃ z j, inventory.atom p = (X z).array j) ∧
        (∀ t, ∃! c : T ⊕ D,
          (Sum.elim Subtype.val (fun u => (slotCut S level len start top u.val).val) c) ≤ (streams.box t).lower movie ∧
          (streams.footprint t).finsetCells ⊆ Sum.elim (fun z => arena z \ arrays z) direct c) ∧
        (∀ t, EventStreamProtectionWithFar B movie (streams.box t) (streams.normal t) buffer arraySpace guard) ∧
        (∀ t,
          (∃ z p, let j := (H z).normal p
            streams.normal t = movie.succAbove j ∧
            ((H z).box p).lower j ≤ (streams.box t).lower (movie.succAbove j) ∧
            (streams.box t).upper (movie.succAbove j) ≤ ((H z).box p).upper j ∧
            (streams.box t).lower (movie.succAbove j) ≡ ((H z).box p).lower j [ZMOD (M : ℤ)] ∧
            (streams.footprint t).finsetCells ⊆ arena z \ arrays z ∧
            (∀ q, (streams.footprint t).SeparatedBy (arrayFootprint movie ((X z).array q) scale) (arraySpace : ℤ))) ∨
          (∃ (d : D) (k : Fin 2), let j := StartingColumnCollar.normal k
            streams.normal t = movie.succAbove j ∧
            (streams.box t).lower (movie.succAbove j) = ((C d).face k).lower j ∧
            (streams.box t).upper (movie.succAbove j) = ((C d).face k).upper j ∧
            (streams.footprint t).finsetCells ⊆ (C d).directBase ∧
            (streams.footprint t).SeparatedBy (C d).original.footprint (clear : ℤ))) ∧
        Disjoint ports physical ∧
        PositiveArrayStage B.finsetCells (ArrayBoundary.empty P movie scale) inventory (physical ∪ ports) start height := by
  classical
  obtain ⟨Dq, hDq, exterior⟩ :=
    (hP.deleteAxisPalette movie).exists_positiveGuardedProjectedEventExterior_with_stationaryAtlas_three
  refine ⟨Dq, hDq, fun M hM hDM floor => ?_⟩
  obtain ⟨width, hWide, hFloor, retile⟩ := hP.exists_primitiveWindowRetiler_four M hM floor
  refine ⟨width, hWide, hFloor, fun guard hg => ?_⟩
  have hQM : ∀ R ∈ deleteAxisPalette P movie, ∀ j, (R j : ℕ) ∣ (M : ℕ) := by
    intro R hR j
    obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp hR
    exact hM A hA (movie.succAbove j)
  obtain ⟨qMinimum, hQMin, exterior⟩ := exterior M hQM hDM
  obtain ⟨minimum, lower, upper, ordinaryTime, ordinaryTransverse, aperture, radius, need, hMin, hLo, hUp, hOrd, hTransverse,
    hAper, hRadius, hTransWidth, hNeed, hNeedEq, compiler⟩ := exists_shoulderedCompileWallActualEventPayload_four hP M movie hM width hWide retile guard hg
  refine ⟨qMinimum, hQMin, minimum, lower, upper, ordinaryTime, ordinaryTransverse, aperture, radius, need, hMin, hLo, hUp, hOrd, hTransverse,
    hAper, hRadius, hTransWidth, hNeed, hNeedEq, fun scale K N nativeBound ha => ?_⟩
  obtain ⟨qFat, qClear, hFat, hClear, exterior⟩ := exterior scale K N nativeBound ha
  refine ⟨qFat, qClear, hFat, hClear, ?_⟩
  intro packetGap receiverDepth chartFat hG hF ι σ V E _ _ _ S B start height level len anchor side f L stationaryBoxes stationaryActual
    bound clear collarMargin buffer arrayBound arrayGap arraySpace top stationary T D A F carrier parked physical
    hMeet hParts hCarrier hCarrierFit hStat hStatClear hPer hMargins hScale hHeight hClr
    C core path omitted room R guardBoxes mesh hMesh layout q arrivalSide remote receive
    own tube lead late n input arena direct X arrays Q hRead hDirectFit hFoot hSizes hCut hApart hRoom hCore H hPrimFar hDirectFar hBuM hInside hPair
    hCoreUnion hOmit hFinal hRaw hMeshFat _hAmbient hRCut hSCut hRG hGB hStatIn hRP hSP hRNonspan hSNonspan
    hGuard hSS hRS hArena hRoomDiv hLinkDiv hRHalo hSHalo hRooms hOwn hRemote hFit hLength hTubeIn hLeadApart
    hLeadStat hLeadPair hCount hNat hOmitFit hSep hDepth hRequired hFar hActual hInterior hGuardGeom
  have hStrictRoom (j : Fin 3) : B.lower j < B.upper j := by
    have h := (Int.ofNat_lt.mpr (hFat.trans_le hF)).trans_le (_hAmbient j)
    omega
  have hQ := exterior packetGap receiverDepth chartFat hG hF B R guardBoxes stationaryBoxes mesh hMesh layout
    own q arrivalSide remote omitted receive hMeshFat hRCut hSCut hRG hGB hStatIn hRP hSP
    hRNonspan hSNonspan hGuard hSS hRS hArena hRoomDiv hLinkDiv hRHalo hSHalo hRooms hOwn hRemote hFit
    hLength hTubeIn hLeadApart hLeadStat hLeadPair (Or.inr hStrictRoom) hCount hNat hOmitFit hSep hDepth hRequired hFar
  let Vroom (p : σ) := (stationaryBoxes p).finsetCells
  let excluded := late ∪ Finset.univ.biUnion omitted
  have hStatPair : ((Finset.univ : Finset σ) : Set σ).PairwiseDisjoint Vroom := by
    intro p _ r _ hn
    exact (hSS hn).disjoint_finsetCells (by norm_num)
  have hVroom (p : σ) : Vroom p ⊆ B.finsetCells \ excluded := by
    intro x hx
    refine Finset.mem_sdiff.mpr ⟨(hStatIn p).finsetCells_subset hx, ?_⟩
    intro hd
    rcases Finset.mem_union.mp hd with hL | hO
    · rcases Finset.mem_union.mp hL with hA | hLead
      · have hSub : layout.innerNetwork ⊆ layout.arena := by
          rw [← (layout.partition (Int.natCast_pos.mpr hMesh)).2]
          exact Finset.subset_union_right
        have hHalo : x ∈ (paletteHalo (stationaryBoxes p) 1).finsetCells := by
          have hp := ((stationaryBoxes p).mem_finsetCells_iff x).mp hx
          apply ((paletteHalo (stationaryBoxes p) 1).mem_finsetCells_iff x).mpr
          intro j
          have h := hp j
          change (stationaryBoxes p).lower j - 1 ≤ x j ∧ x j < (stationaryBoxes p).upper j + 1
          omega
        exact Finset.disjoint_left.mp (hSHalo p) (hSub hA) hHalo
      · obtain ⟨t, _, ht⟩ := Finset.mem_biUnion.mp hLead
        have h := (nativeWideLead_shell (R (own t)) mesh (q t) (arrivalSide t) (hLength t)).nested
          (Int.natCast_nonneg mesh)
        exact Set.disjoint_left.mp (hLeadStat t p) (((tube t).mem_finsetCells_iff x).mp (h.finsetCells_subset ht))
          (((stationaryBoxes p).mem_finsetCells_iff x).mp hx)
    · obtain ⟨t, _, ht⟩ := Finset.mem_biUnion.mp hO
      exact Finset.disjoint_left.mp ((hRS t p).disjoint_finsetCells (by norm_num)) (hOmitFit t ht) hx
  have hCoarse :
      finiteRegionCharge Q (B.finsetCells \ (excluded ∪ Finset.univ.biUnion Vroom)) = 0 →
      FiniteRegionTiling Q (B.finsetCells \ (excluded ∪ Finset.univ.biUnion Vroom)) := by
    simpa only [excluded, Vroom, late, lead, Finset.union_assoc, Finset.union_left_comm, Finset.union_comm] using hQ
  have hProjected :
      finiteRegionCharge Q (B.finsetCells \ ((stationary ∪ late) ∪ Finset.univ.biUnion omitted)) = 0 →
      FiniteRegionTiling Q (B.finsetCells \ ((stationary ∪ late) ∪ Finset.univ.biUnion omitted)) := by
    have h := FiniteRegionTiling.fillAroundStoredArrayRooms Finset.univ Vroom stationaryActual B.finsetCells excluded
      hStatPair (fun p _ => hVroom p) (fun p _ => hActual p) (fun p _ => hInterior p) hCoarse
    simpa only [stationary, excluded, Finset.union_assoc, Finset.union_left_comm, Finset.union_comm] using h
  exact compiler S B start height level len anchor side f L stationary late scale bound clear collarMargin buffer arrayBound arrayGap arraySpace
    hMeet hParts hCarrier hCarrierFit hStat hStatClear hPer hMargins hScale hHeight hClr C core path omitted room
    X hRead hDirectFit hFoot hSizes hCut hApart hRoom hCore H hPrimFar hDirectFar hBuM hInside hPair hCoreUnion hOmit hFinal hRaw
    hProjected hGuardGeom

end ContinuousRectangleTilings.LiteralCohortTags
