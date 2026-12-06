import Theorems.RectangleTilingsUniformScaleTwoSidedCohortPayload
import Theorems.RectangleTilingsActualEventCountBudget
import Theorems.RectangleTilingsEventSharedPhaseSchedule

/-! Uniform physical event construction from actual guarded native and regular geometry. -/
set_option autoImplicit false
set_option maxHeartbeats 11000000
set_option maxRecDepth 21000
noncomputable section

namespace ContinuousRectangleTilings.LiteralCohortTags

open ProjectedArray RectilinearNetworkSkeleton PrivateCohortComb
open scoped BigOperators

/-- The auxiliary palette and both microscopic phase parameters are chosen
before any event count. Both the projected and the upper auxiliary tilings
are constructed inside the actual positive event stage. -/
theorem exists_uniformActualGuardedEvent_four {P : Finset (Box 4)}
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
      ∀ {ι σ : Type} [Fintype σ] (S : Finset ι) (B : HalfOpenLatticeBox 3) (start : ℤ) (height : ℕ)
        (level : ι → ℤ) (len : ι → ℕ) (anchor : ι → Site 3) (side : ι → Fin 3 → Bool)
        (f L : ι → Fin 3 → ℕ) (stationaryBoxes : σ → HalfOpenLatticeBox 3)
        (stationaryActual : σ → Finset (Site 3))
        (clear collarMargin arrayGap : ℕ),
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
      S.card ≤ maxPorts → Fintype.card σ ≤ stationaryBound →
      (∀ p ∈ S, 0 < len p ∧ level p < top ∧ start < level p + (len p : ℤ)) →
      (∀ p ∈ S, (A p).Partitions) →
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
      finiteRegionCharge Q (B.finsetCells \ parked) = 0 →
      (∀ z, finiteRegionCharge Q (cohortPrefixBase S level len start top F carrier z) = 0) →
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
  obtain ⟨Dq, hDq, compile⟩ := exists_compileGuardedActualEvent_withHeldRooms_four hP movie
  refine ⟨Dq, hDq, fun M hM hDM floor guard hg => ?_⟩
  obtain ⟨qMinimum, hQMin, minimum, lower, upper, ordinaryUpper, width, aperture, need, hMin, hLo, hUp, hOrd,
    hWidth, hAper, hNeed, hNeedEq, compile⟩ := compile M hM hDM floor guard hg
  refine ⟨qMinimum, hQMin, minimum, lower, upper, ordinaryUpper, width, aperture, need, hMin, hLo, hUp, hOrd,
    hWidth, hAper, hNeed, hNeedEq, ?_⟩
  obtain ⟨c, d, hCD, hc, hd, _, phases⟩ := exists_eventSharedPhaseSchedule M ordinaryUpper
  obtain ⟨DH, _, upperFill⟩ := exists_actualTwoSidedCohortPayload_uniformScale_four hP M c d movie ordinaryUpper minimum
    hc hd hCD hM
  obtain ⟨period, hDH, hMP, hPeriods, phases⟩ := phases DH
  have hAuxPeriod : ∀ R ∈ auxiliaryBarPalette M c d, ∀ j, (R j : ℕ) ∣ (period : ℕ) :=
    fun R hR j => (hPeriods R hR j).1
  obtain ⟨hMinimum, _, upperFill⟩ := upperFill period hAuxPeriod hMP hDH
  refine ⟨c, d, period, hCD, hc, hd, hMP, hAuxPeriod, fun scaleFloor => ?_⟩
  obtain ⟨scale, hScale, hScaleBound, hPhase, hOriginalPhase, chooseMesh⟩ :=
    phases (max scaleFloor (max qMinimum hMinimum))
  have hQScale : qMinimum ≤ scale := (le_max_left _ _).trans ((le_max_right _ _).trans hScaleBound)
  have hHScale : hMinimum ≤ scale := (le_max_right _ _).trans ((le_max_right _ _).trans hScaleBound)
  obtain ⟨KH, nativeFat, nativeClear, hNativeFat, hNativeClear, upperFill⟩ :=
    upperFill scale hHScale hPhase
  refine ⟨scale, hScale, (le_max_left _ _).trans hScaleBound, hQScale, hPhase, hOriginalPhase,
    KH, nativeFat, nativeClear, hNativeFat, hNativeClear, fun K baseFat basePad baseOpening => ?_⟩
  obtain ⟨nativeAperture, pad, fineT, opening, hAp2, hFat, hPad, hApPad, hPadT,
    hPeriodT, hMT, hOpen, hOpenFit, chooseEnlargement⟩ := chooseMesh baseFat basePad baseOpening
  refine ⟨nativeAperture, pad, fineT, opening, hAp2, hFat, hPad, hApPad, hPadT,
    hPeriodT, hMT, hOpen, hOpenFit, chooseEnlargement, fun maxPorts stationaryBound => ?_⟩
  let maximumNodes := 2 * (37 * maxPorts + stationaryBound) + 2
  let qCount := (maximumNodes * maximumNodes) ^ 3 + 26 * (12 * maxPorts)
  obtain ⟨qFat, qClear, hQFat, hQClear, compile⟩ := compile scale K qCount maxPorts hQScale
  obtain ⟨arrayBound, upperFill⟩ := upperFill maxPorts
  obtain ⟨regularFat, regularClear, hRegularFat, hRegularClear, upperFill⟩ :=
    upperFill (50 * maxPorts + 23) (2 * maxPorts)
  refine ⟨arrayBound, qFat, qClear, regularFat, regularClear, hQFat, hQClear, hRegularFat, hRegularClear,
    fun packetGap receiverDepth chartFat nativeGap nativeDepth hgQ hfQ hgN hgR hDep => ?_⟩
  obtain ⟨bound, upperFill⟩ := upperFill nativeGap nativeDepth hgN hgR hDep
  refine ⟨bound, ?_⟩
  intro ι σ _ S B start height level len anchor side f L stationaryBoxes stationaryActual clear collarMargin arrayGap
    top stationary T D A F carrier parked physical hMax hStatCount
    hMeet hParts hCarrier hCarrierFit hStat hStatClear hPer hMargins hHeight hClear
    C path omitted R guardBoxes enlargement W order fine q arrivalSide plane array mesh wing hMesh hPairLayout receive
    localLayout layout remote room own tube lead late lateAt core input arena direct Q slotInput raw
    hRead hDirectFit hFoot hSizes hCut hApart hInside hPair hOmit hFinal hRaw
    hMeshFat hAmbient hRCut hSCut hRG hGB hStatIn hRP hSP hRNonspan hSNonspan
    hGuard hSS hRS hArena hRHalo hSHalo hOwn hFit hLength hTubeIn hLeadApart hLeadStat
    hLeadPair hLive hOmitFit hSep hDepth hRequired hFar
    hLabels hCoreWide hMeshPer hPath hNative hFine hPlane hTang hNativeDepth hWindow
    hWideLength hRegularMesh hArrayGap hIDis hIPair hIIn hLate hRawCore hPackWidth
    hActual hInterior hGuardGeom
  obtain ⟨hRooms, hLinks, hSlots, hCuts⟩ := cohort_room_link_budgets S level len start top maxPorts hMax
  let n := 2 * (Fintype.card ↥S + Fintype.card σ + Fintype.card (CohortRooms S level len start top) +
    (Fintype.card (CohortLinks S level len start top) + Fintype.card (Slot S level len start top)) +
    Fintype.card (CohortRooms S level len start top)) + 2
  have hNativeCount : Fintype.card ↥S ≤ maxPorts := by simpa only [Fintype.card_coe] using hMax
  have hNodes : n ≤ maximumNodes := by
    dsimp only [n, maximumNodes]
    omega
  have hQCount : (n * n) ^ 3 + 26 * Fintype.card (CohortRooms S level len start top) ≤ qCount :=
    Nat.add_le_add (Nat.pow_le_pow_left (Nat.mul_le_mul hNodes hNodes) _) (Nat.mul_le_mul_left _ hRooms)
  have hY (t : D) : (C t).footprintWidth 1 + (C t).collarWidth 0 ≤ (C t).carrierWidth 1 :=
    ((hSizes t 1).2.2).trans' (Nat.le_add_right _ _)
  have hZ (t : D) : (C t).footprintWidth 2 + (C t).collarWidth 1 ≤ (C t).carrierWidth 2 :=
    ((hSizes t 2).2.2).trans' (Nat.le_add_right _ _)
  have hCollar (t : D) (j : Fin 2) : (M : ℕ) ∣ (C t).collarWidth j := by
    fin_cases j
    · exact (hSizes t 1).2.1
    · exact (hSizes t 2).2.1
  have roomFit (z : T) : (room z).finsetCells ⊆ core z := by
    intro x hx
    apply Finset.mem_union_right _ (Finset.mem_union_left _ ?_)
    exact Finset.mem_biUnion.mpr ⟨Sum.inl (localCohortOutputRoom order z), Finset.mem_univ _,
      Finset.mem_union_left _ hx⟩
  have localInLayout (z : T) : (localLayout z).innerNetwork ⊆ layout.arena := by
    have hn : (localLayout z).innerNetwork ⊆ (localLayout z).arena := by
      rw [← ((localLayout z).partition (Int.natCast_pos.mpr hMesh)).2]
      exact Finset.subset_union_right
    intro x hx
    have h := ProtectedNetworkLayout.sigmaFamily_arena localLayout
      (twoSidedCohortLayout_pairwise S level len start top W order arrivalSide mesh hMesh hPairLayout)
    change layout.arena = _ at h
    rw [h]
    exact Finset.mem_biUnion.mpr ⟨z, Finset.mem_univ _, hn hx⟩
  have leadInTube (t : Slot S level len start top) : (lead t).finsetCells ⊆ (tube t).finsetCells :=
    ((nativeWideLead_shell _ _ _ _ (hLength t)).nested (Int.natCast_nonneg mesh)).finsetCells_subset
  have hCohortNative (z : T) : Fintype.card (CohortNative z) ≤ 2 * maxPorts := by
    simp only [CohortNative, Fintype.card_coe]
    exact (show (groups S level len start top z).card ≤ Fintype.card (Slot S level len start top) from
      Finset.card_le_univ _).trans hSlots
  have choosePayload (z : T) : Nonempty (CohortCoreCover M minimum (core z) ×
      (Σ X : PhysicalCohortArrayPattern P M movie (input z) (room z) scale arrayGap (z.val - start).toNat arrayBound,
        AuxiliaryBasePrimitiveCover M ordinaryUpper bound ((arena z) \ X.region))) := by
    have hCap : room z = placedGridCore mesh (array z) :=
      (twoSidedCohortLayout_outputRoom W order arrivalSide q array hLabels mesh hMesh z).2
    have hSize (j : Fin 3) : (footprintPackingWidth (M : ℕ) scale arrayGap arrayBound : ℤ) ≤
        (room z).upper j - (room z).lower j := by
      rw [hCap]
      have h := Int.ofNat_le.mpr hPackWidth
      change (footprintPackingWidth (M : ℕ) scale arrayGap arrayBound : ℤ) ≤
        (array z j * gridPitch mesh + 2 * (mesh : ℤ)) -
          (array z j * gridPitch mesh + mesh)
      omega
    exact upperFill S hMax A level len start top C W order (R ∘ own) fine q array arrivalSide plane path fineT enlargement
      arrayGap hMesh z hParts hCarrier hRead hCollar hY hZ (hRaw z) hLabels hCoreWide hMeshPer
      (fun t => hPath t.val) (fun t => hNative t.val) (fun t => hFine t.val) (fun t => hPlane t.val)
      (fun t => hTang t.val) (fun t => hNativeDepth t.val) hWindow (fun t => hWideLength t.val)
      hRegularMesh hArrayGap (fun t => (hLeadApart t.val).mono (localInLayout z) (leadInTube t.val))
      (fun t u h => (hLeadPair (fun e => h (Subtype.ext e))).mono (leadInTube t.val) (leadInTube u.val))
      (cohort_localPayload_count_le S level len start top z maxPorts hMax) (hCohortNative z)
      (fun t => hIDis t.val) (fun t u h => hIPair (fun e => h (Subtype.ext e))) (fun t => hIIn t.val)
      (fun t => hLate z (own t.val)) (fun t => hRP (own t.val)) (hRawCore z) hSize
  let payload (z : T) := Classical.choice (choosePayload z)
  let X (z : T) := (payload z).2.1
  have hCore (z : T) : CohortCoreCover M minimum (core z) := (payload z).1
  have hAux (z : T) : AuxiliaryBasePrimitiveCover M ordinaryUpper bound (arena z \ (X z).region) := (payload z).2.2
  have hCoreUnion : Finset.univ.biUnion core = (Finset.univ.biUnion path) ∪ late :=
    actualTwoSidedCohortCores_cover W order arrivalSide mesh hMesh hPairLayout (R ∘ own) q path
  obtain ⟨hRoomDiv, hLinkDiv⟩ := commonTwoSidedCohortLayout_meshEndpoints W order arrivalSide mesh hMesh hPairLayout
  have hSeparated := commonTwoSidedCohortLayout_rooms_separated W order arrivalSide mesh hMesh hPairLayout
  have hReadRemote (t : Slot S level len start top) :
      layout.room (remote t) = placedGridRoom mesh (q t) ∧ layout.roomCore (remote t) = placedGridCore mesh (q t) := by
    have h := commonTwoSidedCohortLayout_nativeRoom (side := arrivalSide) hLabels mesh hMesh hPairLayout t
    exact ⟨h.1, h.2.1⟩
  obtain ⟨ports, inventory, streams, hWidth, hStreamPair, hAtoms, hAllAtoms, hProvenance, hPositive⟩ :=
    compile packetGap receiverDepth chartFat hgQ hfQ S B start height level len anchor side f L
    stationaryBoxes stationaryActual bound clear collarMargin arrayBound arrayGap hMeet hParts hCarrier hCarrierFit
    hStat hStatClear hPer hMargins hScale hHeight hClear C core path omitted room R guardBoxes mesh hMesh layout q
    arrivalSide remote receive X hRead hDirectFit hFoot hSizes hCut hApart roomFit hCore hAux hInside hPair
    hCoreUnion hOmit hFinal hRaw hMeshFat hAmbient hRCut hSCut hRG hGB hStatIn hRP hSP hRNonspan hSNonspan
    hGuard hSS hRS hArena hRoomDiv (fun e j => (hLinkDiv e j).2.2) hRHalo hSHalo hSeparated hOwn hReadRemote hFit
    hLength hTubeIn hLeadApart hLeadStat hLeadPair hLive hQCount hNativeCount hOmitFit hSep hDepth hRequired hFar
    hActual hInterior hGuardGeom
  have hDirectCount : Fintype.card D ≤ Fintype.card (Slot S level len start top) := by
    change Fintype.card ↥(startingCollarSlots S level len start top) ≤ _
    simpa only [Fintype.card_coe, Finset.card_univ, startingCollarSlots] using
      (Finset.card_filter_le (s := (Finset.univ : Finset (Slot S level len start top)))
        (p := fun t => t.val.2 = false ∧ eventMode S level len start top t.val.1 = .startingParked))
  have hPortCount : streams.count ≤ 4 * maxPorts * max bound 2 := by
    have hC : Fintype.card T ≤ 2 * maxPorts := hCuts
    have hD : Fintype.card D ≤ 2 * maxPorts := hDirectCount.trans hSlots
    have hSum : Fintype.card (T ⊕ D) ≤ 4 * maxPorts := by
      rw [Fintype.card_sum]
      exact (Nat.add_le_add hC hD).trans (by omega)
    exact streams.count_le.trans (Nat.mul_le_mul_right _ hSum)
  let keys (z : T) : Finset (ArrayCarrier P) := Finset.univ.image
    (fun j => (((X z).array j).tile, ((X z).array j).anchor))
  have hKeys : inventory.carriers ⊆ Finset.univ.biUnion keys := by
    intro p hp
    obtain ⟨z, j, h⟩ := hAllAtoms p hp
    refine Finset.mem_biUnion.mpr ⟨z, Finset.mem_univ _, Finset.mem_image.mpr ⟨j, Finset.mem_univ _, ?_⟩⟩
    exact (congrArg (fun a : Atom P => (a.tile, a.anchor)) h).symm
  have hEachCount (z : T) : (keys z).card ≤ arrayBound := by
    calc
      _ ≤ Fintype.card (Fin (X z).count) := by
        simpa only [keys, Finset.card_univ] using (Finset.card_image_le
          (s := (Finset.univ : Finset (Fin (X z).count)))
          (f := fun j => (((X z).array j).tile, ((X z).array j).anchor)))
      _ ≤ _ := by simpa only [Fintype.card_fin] using (X z).count_le
  have hArrayCount : inventory.carriers.card ≤ 2 * maxPorts * arrayBound := calc
    _ ≤ (Finset.univ.biUnion keys).card := Finset.card_le_card hKeys
    _ ≤ ∑ z : T, (keys z).card := Finset.card_biUnion_le
    _ ≤ ∑ _z : T, arrayBound := Finset.sum_le_sum fun z _ => hEachCount z
    _ = Fintype.card T * arrayBound := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ hCuts
  exact ⟨X, ports, inventory, streams, hPortCount, hArrayCount, hWidth, hStreamPair, hAtoms,
    hAllAtoms, hProvenance, hPositive⟩

end ContinuousRectangleTilings.LiteralCohortTags


