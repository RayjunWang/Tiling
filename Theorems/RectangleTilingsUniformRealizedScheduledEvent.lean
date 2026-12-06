import Theorems.RectangleTilingsRealizedUniformEventInputs

/-! The uniform event compiler instantiated on a literal interval of the original realized movie. -/
set_option autoImplicit false
set_option maxHeartbeats 12500000
set_option maxRecDepth 21000
noncomputable section

namespace ContinuousRectangleTilings.LiteralCohortTags

open ProjectedArray RectilinearNetworkSkeleton PrivateCohortComb

/-- Construct a genuine positive four-dimensional event on the original
schedule. Every source name, physical clip, old array and parked lane uses
its literal realization. All projected slice charges follow from the complete
original zero-charge domain. -/
theorem exists_uniformRealizedScheduledEvent_four {P : Finset (Box 4)}
    (hP : ContinuousRectangleTilings.TwoAxisCondition P) (movie : Fin 4) :
    ∃ Dq : ℕ, 0 < Dq ∧ ∀ (M : ℕ+) (_hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)),
    Dq ≤ (M : ℕ) → ∀ (floor : ℕ) (guard : ℤ), 0 ≤ guard →
    ∃ qMinimum : ℕ, 0 < qMinimum ∧
    ∃ minimum lower upper ordinaryUpper width aperture : ℕ, ∃ need : ℕ → Fin 3 → ℕ,
      0 < minimum ∧ 0 < lower ∧ 0 < upper ∧ 0 < ordinaryUpper ∧ floor ≤ width ∧ 0 < aperture ∧
      (∀ clear j, aperture ≤ need clear j) ∧
      (∀ clear (j : Fin 3), j ≠ 0 → need clear j = aperture) ∧
    ∃ c d period : ℕ+, Nat.Coprime c d ∧ ordinaryUpper ≤ c ∧ ordinaryUpper ≤ d ∧
      (M : ℕ) ∣ (period : ℕ) ∧
      (∀ R ∈ auxiliaryBarPalette M c d, ∀ j, (R j : ℕ) ∣ (period : ℕ)) ∧
    ∀ scaleFloor : ℕ, ∃ scale : ℕ, 0 < scale ∧ scaleFloor ≤ scale ∧ qMinimum ≤ scale ∧
      Nat.ModEq (period : ℕ) scale 1 ∧ Nat.ModEq (M : ℕ) scale 1 ∧
    ∃ KH nativeFat nativeClear : ℕ, 0 < nativeFat ∧ 0 < nativeClear ∧
    ∀ K baseFat basePad baseOpening : ℕ, ∃ nativeAperture pad fineT opening : ℕ,
      2 ≤ nativeAperture ∧ baseFat ≤ nativeAperture ∧ basePad ≤ pad ∧ nativeAperture ≤ pad ∧ pad ≤ fineT ∧
      (period : ℕ) ∣ fineT ∧ (M : ℕ) ∣ fineT ∧ baseOpening ≤ opening ∧ 14 * fineT + 3 * pad ≤ opening ∧
      (∀ requested : ℕ, ∃ enlargement : ℕ,
        requested ≤ wideNativeGridScale fineT enlargement ∧ requested ≤ wideNativeGridWing fineT enlargement ∧
        (period : ℕ) ∣ wideNativeGridScale fineT enlargement ∧ (period : ℕ) ∣ wideNativeGridWing fineT enlargement ∧
        (M : ℕ) ∣ wideNativeGridScale fineT enlargement ∧ (M : ℕ) ∣ wideNativeGridWing fineT enlargement) ∧
    ∀ (maxPorts stationaryBound : ℕ), ∃ arrayBound qFat qClear regularFat regularClear : ℕ,
      0 < qFat ∧ 0 < qClear ∧ 0 < regularFat ∧ 0 < regularClear ∧
    ∀ packetGap receiverDepth chartFat nativeGap nativeDepth : ℕ,
      qClear ≤ packetGap → qFat ≤ chartFat →
      nativeClear ≤ nativeGap → regularClear ≤ nativeGap → scale * period + nativeGap ≤ nativeDepth →
    ∃ bound : ℕ,
      ∀ {ι σ κ : Type} [DecidableEq ι] [Fintype σ]
        (ambient : HalfOpenLatticeBox 4) (I : Finset ι) (original : ι → HalfOpenLatticeBox 4)
        (kind : ι → DirectionalHoleKind movie)
        (bottomGap topGap length gap countBound maxWidth oldExpansion oldA oldK : ℕ)
        (S₀ : ScheduledDirectionalMovie P ambient I original movie M kind bottomGap topGap length gap countBound
          maxWidth oldExpansion oldA oldK)
        (realized : ScheduledMovieRealization S₀)
        (C₀ : Finset (PhysicalMovieEvent ι)) (_hC₀ : C₀ ∈ S₀.ordered)
        (sub : EventInterval) (_hSub : (S₀.band C₀).lower ≤ sub.lower ∧ sub.upper ≤ (S₀.band C₀).upper)
        (_hSubPos : sub.lower < sub.upper)
        (physicalMinimum physicalClearance : ℕ)
        (_hGeom : ∀ i ∈ I, DirectionalHoleAdmissible ambient (original i) movie M physicalMinimum
          maxWidth physicalClearance (kind i))
        (_hRawPhysical : (I : Set ι).PairwiseDisjoint fun p => (original p).finsetCells)
        (_hGlobal : finiteRegionCharge P (ambient.finsetCells \ realized.rawPhysical) = 0)
        (held : ArrayBoundary P movie scale) (clipIndex : Finset κ) (clips : κ → PeriodicMovieClip M movie)
        (side : ι → Fin 3 → Bool) (L : ι → Fin 3 → ℕ)
        (stationaryBoxes : σ → HalfOpenLatticeBox 3) (stationaryActual : σ → Finset (Site 3))
        (clear collarMargin arrayGap : ℕ),
      let S := regularPhysicalMovieBandInventory I original movie kind sub
      let B := projectedLatticeBox ambient movie
      let start := sub.lower
      let height := sub.width
      let top := start + (height : ℤ)
      let level (p : ι) := (original p).lower movie
      let len (p : ι) := ((original p).upper movie - (original p).lower movie).toNat
      let Fbox (p : ι) := projectedLatticeBox (original p) movie
      let f (p : ι) (j : Fin 3) := ((Fbox p).upper j - (Fbox p).lower j).toNat
      let anchor (p : ι) := openCornerAnchor (Fbox p) (side p)
      let lanes := clipIndex.biUnion (fun p => (clips p).footprint.finsetCells)
      let stationary := Finset.univ.biUnion stationaryActual
      let T := Cut S level len start top
      let D := ↥(startingCollarSlots S level len start top)
      let A (p : ι) := openCornerArenas (anchor p) (side p) (f p) (L p)
      let F (p : ι) := (A p).footprint.finsetCells
      let carrier (p : ι) := (A p).carrier.finsetCells
      let parked := (parkedBandPorts S start height level len).biUnion F ∪ stationary
      let physical := (realized.wrappedPhysical ∩ extrudedRegion movie start height B.finsetCells) ∪
        extrudedRegion movie start height (held.footprintSupport ∪ lanes)
      I.card ≤ maxPorts → Fintype.card σ ≤ stationaryBound →
      stationary = realized.eventRunStationary C₀ ∪ (held.footprintSupport ∪ lanes) →
      (clipIndex : Set κ).PairwiseDisjoint (fun p => (clips p).footprint.finsetCells) →
      Disjoint held.footprintSupport lanes →
      held.footprintSupport ∪ lanes ⊆ B.finsetCells \ ((parkedBandPorts S start height level len).biUnion F ∪
        realized.eventRunStationary C₀) →
      (S : Set ι).PairwiseDisjoint carrier →
      (∀ p ∈ S, carrier p ⊆ B.finsetCells) → stationary ⊆ B.finsetCells →
      (∀ p ∈ S, Disjoint (carrier p) stationary) →
      (∀ p ∈ S, ∀ j, f p j ≤ L p j ∧ (M : ℕ) ∣ L p j) →
      (∀ p ∈ S, 0 < len p → start < level p → level p < top →
        minimum ≤ f p 0 ∧ start + (minimum : ℤ) ≤ level p) →
      (M : ℕ) ∣ height → (guard : ℤ) ≤ clear →
      ∀ (C : D → StartingColumnCollar)
        (path : Slot S level len start top → Finset (Site 3)) (omitted : ↥S → Finset (Site 3))
        (R guardBoxes : ↥S → HalfOpenLatticeBox 3)
        (enlargement : ℕ)
        (W : ∀ z, TwoSidedCohortComb (CohortSize S level len start top z))
        (order : ∀ z, Fin (CohortSize S level len start top z + 1) ≃
          ↥(cohortCombMembers S level len start top z))
        (fine q : Slot S level len start top → Site 3) (arrivalSide : Slot S level len start top → Bool)
        (plane : Slot S level len start top → ℤ) (array : T → Site 3),
      let mesh := wideNativeGridScale fineT enlargement
      let wing := wideNativeGridWing fineT enlargement
      ∀ (hMesh : 0 < mesh)
        (hPairLayout : Pairwise fun z u => Disjoint ((W z).physical mesh hMesh).arena ((W u).physical mesh hMesh).arena)
        (receive : ∀ p, ProjectedReceiverSite (deleteAxisPalette P movie) M scale K packetGap receiverDepth (R p) (omitted p)),
      let localLayout := twoSidedCohortLayout S level len start top W order arrivalSide mesh hMesh
      let layout := commonTwoSidedCohortLayout S level len start top W order arrivalSide mesh hMesh hPairLayout
      let _remote := cohortNativeRoom S level len start top order
      let room (z : T) := (localLayout z).roomCore (localCohortOutputRoom order z)
      let own := eventOwner S level len start top
      let tube (t : Slot S level len start top) := nativeWideLeadTube (R (own t)) mesh (q t) (arrivalSide t) false
      let lead (t : Slot S level len start top) := nativeWideLeadTube (R (own t)) mesh (q t) (arrivalSide t) true
      let _late := layout.innerNetwork ∪ Finset.univ.biUnion (fun t => (lead t).finsetCells)
      let lateAt (z : T) := (localLayout z).innerNetwork ∪
        Finset.univ.biUnion (fun t : CohortNative z => (lead t.val).finsetCells)
      let core (z : T) := (Finset.univ.biUnion fun t : CohortNative z => path t.val) ∪ lateAt z
      let input (z : T) := (groups S level len start top z).biUnion
        (slotTrimmedInput S level len start top F carrier C)
      let arena (z : T) := input z ∪ core z
      let direct (t : D) := (C t).directBase
      let Q := deleteAxisPalette P movie
      let slotInput := slotTrimmedInput S level len start top F carrier C
      let raw := slotRawInput S level len start top F carrier
      (∀ t, (C t).original.gTerminal = slotRawInput S level len start top F carrier t.val) →
      (∀ t, (C t).original.carrier.IsNestedIn B ∧ (C t).extensionWidth 0 = (C t).extensionWidth 1) →
      (∀ t j, max aperture collarMargin ≤ (C t).footprintWidth j) →
      (∀ t j, let w := (![ (C t).extensionWidth 0, (C t).collarWidth 0, (C t).collarWidth 1] : Fin 3 → ℕ) j
        need clear j ≤ w ∧ (M : ℕ) ∣ w ∧ (C t).footprintWidth j + w + collarMargin ≤ (C t).carrierWidth j) →
      (∀ z : T, start + (lower : ℤ) ≤ z.val ∧ z.val + (upper : ℤ) ≤ top) →
      (∀ z : T, Disjoint (input z) (core z)) →
      (∀ x : T ⊕ D, (Sum.elim arena direct x) ⊆ B.finsetCells \ parked) →
      Pairwise (fun x y : T ⊕ D => Disjoint (Sum.elim arena direct x) (Sum.elim arena direct y)) →
      Finset.univ.biUnion omitted =
        ((S.biUnion fun p => (eventMode S level len start top p).nativeTerminals (anchor p) (side p) (f p) (L p)) ∪
          Finset.univ.biUnion path) ∪ Finset.univ.biUnion (fun t => (C t).directCore) →
      chartFat ≤ mesh → (∀ j, (chartFat : ℤ) ≤ B.upper j - B.lower j) →
      (∀ p j, IsCoarseAtlasCut B 0 mesh chartFat j ((R p).lower j) ∧
        IsCoarseAtlasCut B 0 mesh chartFat j ((R p).upper j)) →
      (∀ p j, IsCoarseAtlasCut B 0 mesh chartFat j ((stationaryBoxes p).lower j) ∧
        IsCoarseAtlasCut B 0 mesh chartFat j ((stationaryBoxes p).upper j)) →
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
      (∀ p, Disjoint layout.arena (paletteHalo (R p) 1).finsetCells) →
      (∀ p, Disjoint layout.arena (paletteHalo (stationaryBoxes p) 1).finsetCells) →
      (∀ t, (receive (own t)).axis = 2 ∧ (receive (own t)).side = arrivalSide t) →
      (∀ t j, j ≠ (2 : Fin 3) → (R (own t)).lower j ≤ (placedGridRoom mesh (q t)).lower j ∧
        (placedGridRoom mesh (q t)).upper j ≤ (R (own t)).upper j) →
      (∀ t, (mesh : ℤ) ≤ (nativeWideLeadEnds (R (own t)) mesh (q t) (arrivalSide t)).2 -
        (nativeWideLeadEnds (R (own t)) mesh (q t) (arrivalSide t)).1) →
      (∀ t, (tube t).IsNestedIn (guardBoxes (own t))) →
      (∀ t, Disjoint layout.arena (tube t).finsetCells) →
      (∀ t p, Disjoint (tube t).cells (stationaryBoxes p).cells) →
      (Pairwise fun t u => Disjoint (tube t).finsetCells (tube u).finsetCells) →
      Nonempty ↥S →
      (∀ p, omitted p ⊆ (R p).finsetCells) →
      (Pairwise fun p r => (R p).SeparatedBy (R r) (2 * ((scale * M + packetGap : ℕ) : ℤ))) →
      (receiverDepth : ℤ) ≤ chartFat → (∀ p, (receive p).required < chartFat) →
      (∀ p, if (receive p).side then B.lower (receive p).axis < (R p).lower (receive p).axis
        else (R p).upper (receive p).axis < B.upper (receive p).axis) →
      (∀ z j, (W z).roomSite (terminal j) = reindexSite cohortRoutingAxes ((order z j).val.elim q array)) →
      minimum ≤ mesh → (M : ℕ) ∣ mesh →
      (∀ t, CohortCoreCover M minimum (path t)) →
      (∀ t, NativeAuxiliaryBranch nativeFat (slotInput t) (path t)
        (nativeLandingRoom (R (own t)) fineT wing (fine t) (arrivalSide t) (plane t))) →
      (∀ t j, j ≠ (2 : Fin 3) → fine t j = wideNativeFineLabel enlargement (q t j)) →
      (∀ t, (R (own t)).lower 2 ≤ plane t ∧ plane t ≤ (R (own t)).upper 2) →
      (∀ t j, j ≠ (2 : Fin 3) →
        let land := nativeLandingRoom (R (own t)) fineT wing (fine t) (arrivalSide t) (plane t)
        (R (own t)).lower j ≤ land.lower j ∧ land.upper j ≤ (R (own t)).upper j) →
      (∀ t, ((scale * period + nativeGap : ℕ) : ℤ) ≤ (if arrivalSide t then plane t - (R (own t)).lower 2
        else (R (own t)).upper 2 - plane t)) →
      (projectedOutletWindowWidth period scale KH nativeGap : ℤ) ≤ mesh →
      (∀ t, (max mesh nativeDepth : ℤ) ≤
        (nativeWideLeadEnds (R (own t)) mesh (q t) (arrivalSide t)).2 -
        (nativeWideLeadEnds (R (own t)) mesh (q t) (arrivalSide t)).1) →
      regularFat ≤ mesh → regularClear ≤ arrayGap →
      (∀ t, Disjoint (slotInput t) (path t)) →
      (Pairwise fun t u => Disjoint (slotInput t ∪ path t) (slotInput u ∪ path u)) →
      (∀ t, slotInput t ∪ path t ⊆ (R (own t)).finsetCells) →
      (∀ z p, Disjoint (lateAt z) (R p).finsetCells) →
      (∀ z, Disjoint ((groups S level len start top z).biUnion raw) (core z)) →
      footprintPackingWidth (M : ℕ) scale arrayGap arrayBound ≤ mesh →
      (∀ p, stationaryActual p ⊆ (stationaryBoxes p).finsetCells) →
      (∀ p, FiniteRegionTiling Q ((stationaryBoxes p).finsetCells \ stationaryActual p)) →
      (∀ t (Q : HalfOpenLatticeBox 3), Q.finsetCells ⊆ direct t →
        (∀ j, Q.lower j < Q.upper j) →
        (if (C t).reflected 0 then Q.upper 0 + (clear : ℤ) ≤ (C t).original.footprint.lower 0
         else (C t).original.footprint.upper 0 + (clear : ℤ) ≤ Q.lower 0) →
        (∀ z, Disjoint (arena z) (Q.guardNeighborhood guard).finsetCells) ∧
        (∀ d ≠ t, Disjoint (direct d) (Q.guardNeighborhood guard).finsetCells)) →
      ∃ X : ∀ z : T, PhysicalCohortArrayPattern P M movie (input z) (room z) scale arrayGap
        (z.val - start).toNat arrayBound,
      let arrays (z : T) := (X z).region
      ∃ ports : Finset (Site 4), ∃ inventory : ArrayBoundary P movie scale,
        ∃ streams : LiteralMoviePorts M movie top upper (Fintype.card (T ⊕ D) * max bound 2) true ports,
        streams.count ≤ 4 * maxPorts * max bound 2 ∧
        inventory.carriers.card ≤ 2 * maxPorts * arrayBound ∧
        (∀ t j, j ≠ streams.normal t → (width : ℤ) ≤ (streams.box t).upper j - (streams.box t).lower j) ∧
        (Pairwise fun t u => (streams.footprint t).SeparatedBy (streams.footprint u) guard) ∧
        (∀ z j, (((X z).array j).tile, ((X z).array j).anchor) ∈ inventory.carriers ∧
          inventory.atom (((X z).array j).tile, ((X z).array j).anchor) = (X z).array j) ∧
        (∀ p ∈ inventory.carriers, ∃ z j, inventory.atom p = (X z).array j) ∧
        (∀ t, ∃! c : T ⊕ D,
          (Sum.elim Subtype.val (fun u => (slotCut S level len start top u.val).val) c) ≤ (streams.box t).lower movie ∧
          (streams.footprint t).finsetCells ⊆ Sum.elim (fun z => arena z \ arrays z) direct c) ∧
        PositiveArrayStage B.finsetCells (ArrayBoundary.empty P movie scale) inventory (physical ∪ ports) start height := by
  classical
  obtain ⟨Dq, hDq, solve⟩ := exists_uniformActualGuardedEvent_four hP movie
  refine ⟨Dq, hDq, fun M hM hDM floor guard hg => ?_⟩
  obtain ⟨qMinimum, hQM, minimum, lower, upper, ordinaryUpper, width, aperture, need,
    hMin, hLo, hUp, hOrd, hWidth, hAperture, hNeed, hNeedEq,
    c, d, period, hCD, hc, hd, hMP, hPeriod, solve⟩ := solve M hM hDM floor guard hg
  refine ⟨qMinimum, hQM, minimum, lower, upper, ordinaryUpper, width, aperture, need,
    hMin, hLo, hUp, hOrd, hWidth, hAperture, hNeed, hNeedEq, c, d, period, hCD, hc, hd, hMP, hPeriod,
    fun scaleFloor => ?_⟩
  obtain ⟨scale, hScale, hScaleFloor, hQScale, hPhase, hMPhase,
    KH, nativeFat, nativeClear, hNativeFat, hNativeClear, solve⟩ := solve scaleFloor
  refine ⟨scale, hScale, hScaleFloor, hQScale, hPhase, hMPhase, KH, nativeFat, nativeClear,
    hNativeFat, hNativeClear, fun K baseFat basePad baseOpening => ?_⟩
  obtain ⟨nativeAperture, pad, fineT, opening, hAp2, hFat, hPad, hApPad, hPadT,
    hPT, hMT, hOpening, hOpenFit, enlarge, solve⟩ := solve K baseFat basePad baseOpening
  refine ⟨nativeAperture, pad, fineT, opening, hAp2, hFat, hPad, hApPad, hPadT, hPT, hMT, hOpening,
    hOpenFit, enlarge, fun maxPorts stationaryBound => ?_⟩
  obtain ⟨arrayBound, qFat, qClear, regularFat, regularClear, hQFat, hQClear,
    hRegularFat, hRegularClear, solve⟩ := solve maxPorts stationaryBound
  refine ⟨arrayBound, qFat, qClear, regularFat, regularClear, hQFat, hQClear, hRegularFat, hRegularClear,
    fun packetGap receiverDepth chartFat nativeGap nativeDepth hgQ hfQ hgN hgR hDep => ?_⟩
  obtain ⟨bound, solve⟩ := solve packetGap receiverDepth chartFat nativeGap nativeDepth hgQ hfQ hgN hgR hDep
  refine ⟨bound, ?_⟩
  intro ι σ κ _ _ ambient I original kind bottomGap topGap length gap countBound maxWidth oldExpansion oldA oldK
    S₀ realized C₀ hC₀ sub hSub hSubPos physicalMinimum physicalClearance hGeom hRawPhysical hGlobal
    held clipIndex clips side L stationaryBoxes stationaryActual clear collarMargin arrayGap
    S B start height top level len Fbox f anchor lanes stationary T D A F carrier parked physical
    hMax hStatCount hStation hClipPair hHistoryDis hHistory hCarrier hCarrierFit hStat hStatClear hPer hMargins
    hHeight hClear C path omitted R guardBoxes enlargement W order fine q arrivalSide plane array mesh wing hMesh
    hPairLayout receive localLayout layout remote room own tube lead late lateAt core input arena direct Q slotInput raw
    hRead hDirectFit hFoot hSizes hCut hApart hInside hPair hOmit
    hMeshFat hAmbient hRCut hSCut hRG hGB hStatIn hRP hSP hRNonspan hSNonspan hGuard hSS hRS hArena hRHalo
    hSHalo hOwn hFit hLength hTubeIn hLeadApart hLeadStat hLeadPair hLive hOmitFit hSep hDepth hRequired hFar
    hLabels hCoreWide hMeshPer hPath hNative hFine hPlane hTang hNativeDepth hWindow hWideLength hRegularMesh
    hArrayGap hIDis hIPair hIIn hLate hRawCore hPackWidth hActual hInterior hGuardGeom
  obtain ⟨_, hParts, hMeet, hFinal, hRaw, hPhysical⟩ :=
    realized.uniformEventInputs_from_actualSubband hP hM hRawPhysical hGlobal C₀ hC₀ sub hSub hSubPos
      physicalMinimum physicalClearance hGeom held clipIndex clips side L hPer hCarrier hClipPair hHistoryDis hHistory
  have hSMax : S.card ≤ maxPorts := (regularPhysicalMovieBandInventory_card_le I original movie kind sub).trans hMax
  have hFinal' : finiteRegionCharge Q (B.finsetCells \ parked) = 0 := by
    change finiteRegionCharge Q (B.finsetCells \ ((parkedBandPorts S start height level len).biUnion F ∪ stationary)) = 0
    rw [hStation]
    exact hFinal
  obtain ⟨X, ports, inventory, streams, hCount, hACount, hWidths, hD, hAtoms, hAllAtoms, hProvenance, hs⟩ :=
    solve S B start height level len anchor side f L stationaryBoxes stationaryActual clear collarMargin arrayGap
      hSMax hStatCount hMeet hParts hCarrier hCarrierFit hStat hStatClear hPer hMargins hHeight hClear
      C path omitted R guardBoxes enlargement W order fine q arrivalSide plane array hMesh hPairLayout receive
      hRead hDirectFit hFoot hSizes hCut hApart hInside hPair hOmit hFinal' hRaw
      hMeshFat hAmbient hRCut hSCut hRG hGB hStatIn hRP hSP hRNonspan hSNonspan hGuard hSS hRS hArena hRHalo
      hSHalo hOwn hFit hLength hTubeIn hLeadApart hLeadStat hLeadPair hLive hOmitFit hSep hDepth hRequired hFar
      hLabels hCoreWide hMeshPer hPath hNative hFine hPlane hTang hNativeDepth hWindow hWideLength hRegularMesh
      hArrayGap hIDis hIPair hIIn hLate hRawCore hPackWidth hActual hInterior hGuardGeom
  have hEq : physicalBandPunctures S movie start height level len F ∪
      extrudedRegion movie start height stationary = physical := by
    rw [hStation]
    exact hPhysical
  exact ⟨X, ports, inventory, streams, hCount, hACount, hWidths, hD, hAtoms, hAllAtoms, hProvenance, hEq ▸ hs⟩

end ContinuousRectangleTilings.LiteralCohortTags

