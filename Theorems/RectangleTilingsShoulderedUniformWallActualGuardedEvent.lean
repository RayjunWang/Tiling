import Theorems.RectangleTilingsShoulderedCompileWallGuardedHeldEvent
import Theorems.RectangleTilingsShoulderedActualTwoSidedCohort
import Theorems.RectangleTilingsEarlyWallCapAtlas
import Theorems.RectangleTilingsUniformScaleTwoSidedCohortPayload
import Theorems.RectangleTilingsActualEventCountBudget
import Theorems.RectangleTilingsEventSharedPhaseSchedule
import Theorems.RectangleTilingsWallEventSourceOrder

/-! Uniform physical event construction from actual guarded native and regular geometry. -/
set_option autoImplicit false
set_option maxHeartbeats 11000000
set_option maxRecDepth 21000
noncomputable section

namespace ContinuousRectangleTilings.LiteralCohortTags

open ProjectedArray RectilinearNetworkSkeleton PrivateCohortComb
open scoped BigOperators

def ordinaryCohortShoulderWidth (period : ℕ+) (radius : ℤ) (M cutoff space : ℕ) : ℕ :=
  (space + 2 * radius.toNat + M + cutoff + 2) * (period : ℕ)

def ordinaryCohortShoulderMesh (M period : ℕ+) (radius : ℤ)
    (cutoff space maxPorts arrayCount reserve scale K nativeFat regularFat regularClear gap depth arrayGap : ℕ) : ℕ :=
  let paddingGap := max arrayGap (regularClear + 2 * reserve + 2 * (period : ℕ) + 1)
  let span := 2 * (scale * (period : ℕ) + gap) + 2 * gap + K * (scale * (period : ℕ) + period + gap)
  let floor := nativeFat + regularFat + depth + span + 10 * reserve + 3
  let keep := max floor (footprintPackingWidth (M : ℕ) scale paddingGap arrayCount)
  let count := 2 * (50 * maxPorts + 23 + 11 * (2 * maxPorts)) + 2
  let W := ordinaryCohortShoulderWidth period radius M cutoff space
  capRoomTemplateWidth (period : ℕ) keep count (2 * arrayCount * (W - (period : ℕ)))

private abbrev shoulderedWallActualGuardedStatement (P : Finset (Box 4)) (movie : Fin 4) (sourceFirst : Bool) : Prop :=
    ∃ Dq : ℕ, 0 < Dq ∧ ∀ (M : ℕ+) (_hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)),
    Dq ≤ (M : ℕ) → ∀ floor : ℕ, ∃ width : ℕ, 0 < width ∧ floor ≤ width ∧ ∀ (guard : ℤ), 0 ≤ guard →
    ∃ qMinimum : ℕ, 0 < qMinimum ∧
    ∃ minimum lower upper ordinaryTime ordinaryTransverse aperture : ℕ, ∃ (radius : ℤ) (collarCutoff : ℕ) (need : ℕ → Fin 3 → ℕ),
      0 < minimum ∧ 0 < lower ∧ 0 < upper ∧ 0 < ordinaryTime ∧ 0 < ordinaryTransverse ∧ 0 < aperture ∧
      0 < radius ∧ 2 * radius + (M : ℤ) + 1 ≤ (ordinaryTransverse : ℤ) ∧
      (∀ clear j, aperture ≤ need clear j) ∧
      (∀ clear (j : Fin 3), j ≠ 0 → need clear j = aperture) ∧
    ∃ c d period : ℕ+, Nat.Coprime c d ∧ ordinaryTransverse ≤ c ∧ ordinaryTransverse ≤ d ∧
      (M : ℕ) ∣ (period : ℕ) ∧
      (∀ R ∈ auxiliaryBarPalette M c d, ∀ j, (R j : ℕ) ∣ (period : ℕ)) ∧
    ∀ reserve : ℕ, (period : ℤ) ∣ (reserve : ℤ) → 0 < reserve →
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
    ∀ maxPorts : ℕ,
    WallEventSourceOrder sourceFirst nativeClear (scale * (period : ℕ))
      (fun _ _ next => next)
      (fun stationaryBound arrayBound regularFat regularClear packetGap receiverDepth chartFat nativeGap nativeDepth bound =>
      ∀ {ι σ : Type} [Fintype σ] (S : Finset ι) (B : HalfOpenLatticeBox 3) (start : ℤ) (height : ℕ)
        (level : ι → ℤ) (len : ι → ℕ) (anchor : ι → Site 3) (side : ι → Fin 3 → Bool)
        (f L : ι → Fin 3 → ℕ) (stationaryBoxes : σ → HalfOpenLatticeBox 3)
        (stationaryActual : σ → Finset (Site 3))
        (clear collarMargin arrayGap arraySpace : ℕ),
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
      (∀ p, omitted p ⊆ (R p).finsetCells) →
      (Pairwise fun p r => (R p).SeparatedBy (R r) (2 * ((scale * M + packetGap : ℕ) : ℤ))) →
      (receiverDepth : ℤ) ≤ chartFat → (∀ p, (receive p).required < chartFat) →
      (∀ p, if (receive p).side then B.lower (receive p).axis < (R p).lower (receive p).axis
        else (R p).upper (receive p).axis < B.upper (receive p).axis) →
      (∀ z j, (W z).roomSite (terminal j) = reindexSite cohortRoutingAxes ((order z j).val.elim q array)) →
      minimum ≤ mesh → (M : ℕ) ∣ mesh →
      (∀ t, CohortCoreCover M minimum (path t)) →
      ∀ (branch : ∀ t, NativeAuxiliaryBranch (nativeFat + 2 * reserve) (slotInput t) (path t)
        (nativeLandingRoom (R (own t)) fineT wing (fine t) (arrivalSide t) (plane t))),
      (∀ t v, EarlyWallReserve.EligibleBox B ((branch t).chart.cell v) reserve) →
      (∀ t v, EarlyWallReserve.EligibleBox B ((branch t).inputChart.box v) reserve) →
      4 * reserve + (M : ℕ) ≤ chartFat → reserve < chartFat → reserve ≤ collarMargin →
      (∀ t j, j ≠ (2 : Fin 3) → fine t j = wideNativeFineLabel enlargement (q t j)) →
      (∀ t, (R (own t)).lower 2 ≤ plane t ∧ plane t ≤ (R (own t)).upper 2) →
      (∀ t j, j ≠ (2 : Fin 3) →
        let land := nativeLandingRoom (R (own t)) fineT wing (fine t) (arrivalSide t) (plane t)
        (R (own t)).lower j ≤ land.lower j ∧ land.upper j ≤ (R (own t)).upper j) →
      (∀ t, ((scale * period + nativeGap : ℕ) : ℤ) + 2 * (reserve : ℤ) ≤ (if arrivalSide t then plane t - (R (own t)).lower 2
        else (R (own t)).upper 2 - plane t)) →
      (projectedOutletWindowWidth period scale KH nativeGap : ℤ) + 2 * (reserve : ℤ) ≤ mesh →
      (∀ t, (max mesh (nativeDepth + 2 * reserve) : ℤ) ≤
        (nativeWideLeadEnds (R (own t)) mesh (q t) (arrivalSide t)).2 -
        (nativeWideLeadEnds (R (own t)) mesh (q t) (arrivalSide t)).1) →
      regularFat + 2 * reserve ≤ mesh → regularClear + 2 * reserve ≤ arrayGap →
      (∀ t, Disjoint (slotInput t) (path t)) →
      (Pairwise fun t u => Disjoint (slotInput t ∪ path t) (slotInput u ∪ path u)) →
      (∀ t, slotInput t ∪ path t ⊆ (R (own t)).finsetCells) →
      (∀ z p, Disjoint (lateAt z) (R p).finsetCells) →
      (∀ z, Disjoint ((groups S level len start top z).biUnion raw) (core z)) →
      footprintPackingWidth (M : ℕ) scale arrayGap arrayBound ≤ mesh →
      ordinaryCohortShoulderMesh M period radius collarCutoff arraySpace maxPorts arrayBound reserve scale KH
        nativeFat regularFat regularClear nativeGap nativeDepth arrayGap ≤ mesh →
      OrdinaryFarRoom B M reserve arraySpace mesh S L →
      (∀ d j, (C d).carrierWidth j = L (own d.val).val j) →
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
      ∃ H : ∀ z, ShoulderedUpperPrimitives P M movie B z.val (top - z.val).toNat reserve
        (2 * bound) radius arraySpace (arena z) (fun p => arrayFootprint movie ((X z).array p) scale),
      ∃ ports : Finset (Site 4), ∃ inventory : ArrayBoundary P movie scale,
        ∃ streams : LiteralMoviePorts M movie top (width + (M : ℕ)) (Fintype.card (T ⊕ D) * max (2 * bound) 2) true ports,
        streams.count ≤ 4 * maxPorts * max (2 * bound) 2 ∧
        inventory.carriers.card ≤ 2 * maxPorts * arrayBound ∧
        (∀ t j, j ≠ streams.normal t → (width : ℤ) ≤ (streams.box t).upper j - (streams.box t).lower j) ∧
        (Pairwise fun t u => (streams.footprint t).SeparatedBy (streams.footprint u) guard) ∧
        (∀ z j, (((X z).array j).tile, ((X z).array j).anchor) ∈ inventory.carriers ∧
          inventory.atom (((X z).array j).tile, ((X z).array j).anchor) = (X z).array j) ∧
        (∀ p ∈ inventory.carriers, ∃ z j, inventory.atom p = (X z).array j) ∧
        (∀ t, ∃! c : T ⊕ D,
          (Sum.elim Subtype.val (fun u => (slotCut S level len start top u.val).val) c) ≤ (streams.box t).lower movie ∧
          (streams.footprint t).finsetCells ⊆ Sum.elim (fun z => arena z \ arrays z) direct c) ∧
        (∀ t, EventStreamProtectionWithFar B movie (streams.box t) (streams.normal t) reserve arraySpace guard) ∧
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
        PositiveArrayStage B.finsetCells (ArrayBoundary.empty P movie scale) inventory (physical ∪ ports) start height)

/-- The auxiliary palette and both microscopic phase parameters are chosen
before any event count. Both the projected and the upper auxiliary tilings
are constructed inside the actual positive event stage. -/
theorem exists_uniformShoulderedWallActualGuardedEvent_sourceCountsFirst_four {P : Finset (Box 4)}
    (hP : TwoAxisCondition P) (movie : Fin 4) : shoulderedWallActualGuardedStatement P movie true := by
  classical
  obtain ⟨Dq, hDq, compile⟩ := exists_shoulderedCompileWallGuardedActualEvent_withHeldRooms_four hP movie
  refine ⟨Dq, hDq, fun M hM hDM floor => ?_⟩
  obtain ⟨width, hWide, hFloor, compile⟩ := compile M hM hDM floor
  refine ⟨width, hWide, hFloor, fun guard hg => ?_⟩
  obtain ⟨qMinimum, hQMin, minimum, lower, upper, ordinaryTime, ordinaryTransverse, aperture, radius, need,
    hMin, hLo, hUp, hOrd, hTransverse, hAper, hRadius, hTransWidth, hNeed, hNeedEq, compile⟩ := compile guard hg
  obtain ⟨collarCutoff, collarBuild⟩ := hP.exists_shoulderedUpperPrimitives_splitMargins_four M hM radius hRadius
  let paddedUpper := max upper collarCutoff
  refine ⟨qMinimum, hQMin, minimum, lower, paddedUpper, ordinaryTime, ordinaryTransverse, aperture, radius, collarCutoff,
    need, hMin, hLo, hUp.trans_le (le_max_left _ _), hOrd, hTransverse, hAper, hRadius, hTransWidth, hNeed, hNeedEq, ?_⟩
  obtain ⟨c, d, hCD, hc, hd, _, phases⟩ := exists_eventSharedPhaseSchedule M ordinaryTransverse
  obtain ⟨DH, _, upperFill⟩ := exists_shoulderedActualTwoSidedCohortPayload_uniformScale_four hP M c d movie ordinaryTransverse minimum
    hTransverse hc hd hCD hM
  obtain ⟨period, hDH, hMP, hPeriods, phases⟩ := phases DH
  have hAuxPeriod : ∀ R ∈ auxiliaryBarPalette M c d, ∀ j, (R j : ℕ) ∣ (period : ℕ) :=
    fun R hR j => (hPeriods R hR j).1
  refine ⟨c, d, period, hCD, hc, hd, hMP, hAuxPeriod, fun reserve hPeriodR hReserve scaleFloor => ?_⟩
  obtain ⟨hMinimum, _, upperFill⟩ := upperFill period hAuxPeriod hMP hDH reserve hPeriodR
  let scaleNeed := max hMinimum (max collarCutoff (2 * radius.toNat + (M : ℕ) + 1))
  obtain ⟨scale, hScale, hScaleBound, hPhase, hOriginalPhase, chooseMesh⟩ :=
    phases (max scaleFloor (max qMinimum scaleNeed))
  have hQScale : qMinimum ≤ scale := (le_max_left _ _).trans ((le_max_right _ _).trans hScaleBound)
  have hNeedScale : scaleNeed ≤ scale := (le_max_right _ _).trans ((le_max_right _ _).trans hScaleBound)
  have hHScale : hMinimum ≤ scale := (le_max_left _ _).trans hNeedScale
  have hCollarScale : collarCutoff ≤ scale := (le_max_left _ _).trans ((le_max_right _ _).trans hNeedScale)
  have hWidthScale : 2 * radius.toNat + (M : ℕ) + 1 ≤ scale := (le_max_right _ _).trans ((le_max_right _ _).trans hNeedScale)
  obtain ⟨KH, nativeFat, nativeClear, hNativeFat, hNativeClear, upperFill⟩ :=
    upperFill scale hHScale hPhase
  refine ⟨scale, hScale, (le_max_left _ _).trans hScaleBound, hQScale, hPhase, hOriginalPhase,
    KH, nativeFat, nativeClear, hNativeFat, hNativeClear, fun K baseFat basePad baseOpening => ?_⟩
  obtain ⟨nativeAperture, pad, fineT, opening, hAp2, hFat, hPad, hApPad, hPadT,
    hPeriodT, hMT, hOpen, hOpenFit, chooseEnlargement⟩ := chooseMesh baseFat basePad baseOpening
  refine ⟨nativeAperture, pad, fineT, opening, hAp2, hFat, hPad, hApPad, hPadT,
    hPeriodT, hMT, hOpen, hOpenFit, chooseEnlargement, fun maxPorts => ?_⟩
  obtain ⟨arrayBound, upperFill⟩ := upperFill maxPorts
  obtain ⟨regularFat, regularClear, hRegularFat, hRegularClear, upperFill⟩ :=
    upperFill (50 * maxPorts + 23) (2 * maxPorts)
  let sourceBound (gap depth : ℕ) : ℕ :=
    if h : nativeClear ≤ gap ∧ regularClear ≤ gap ∧ scale * (period : ℕ) + gap ≤ depth then
      Classical.choose (upperFill gap depth h.1 h.2.1 h.2.2) + 3 * arrayBound
    else 0
  refine ⟨arrayBound, regularFat, regularClear, hRegularFat, hRegularClear, sourceBound, fun stationaryBound => ?_⟩
  let maximumNodes := 2 * (37 * maxPorts + stationaryBound) + 2
  let qCount := (maximumNodes * maximumNodes) ^ 3 + 26 * (12 * maxPorts)
  obtain ⟨qFat, qClear, hQFat, hQClear, compile⟩ := compile scale K qCount maxPorts hQScale
  refine ⟨qFat, qClear, hQFat, hQClear, ?_⟩
  intro packetGap receiverDepth chartFat nativeGap nativeDepth hgQ hfQ hgN hgR hDep
  let bound := sourceBound nativeGap nativeDepth
  let rawBound := Classical.choose (upperFill nativeGap nativeDepth hgN hgR hDep)
  have hBound : bound = rawBound + 3 * arrayBound := by
    exact dif_pos ⟨hgN, hgR, hDep⟩
  have upperFill := @Classical.choose_spec _ _ (upperFill nativeGap nativeDepth hgN hgR hDep)
  intro ι σ _ S B start height level len anchor side f L stationaryBoxes stationaryActual clear collarMargin arrayGap arraySpace
    top stationary T D A F carrier parked physical hMax hStatCount
    hMeet hParts hCarrier hCarrierFit hStat hStatClear hPer hMargins hHeight hClear
    C path omitted R guardBoxes enlargement W order fine q arrivalSide plane array mesh wing hMesh hPairLayout receive
    localLayout layout remote room own tube lead late lateAt core input arena direct Q slotInput raw
    hRead hDirectFit hFoot hSizes hCut hApart hInside hPair hOmit hFinal hRaw
    hMeshFat hAmbient hRCut hSCut hRG hGB hStatIn hRP hSP hRNonspan hSNonspan
    hGuard hSS hRS hArena hRHalo hSHalo hOwn hFit hLength hTubeIn hLeadApart hLeadStat
    hLeadPair hOmitFit hSep hDepth hRequired hFar
    hLabels hCoreWide hMeshPer hPath hNative hNativeCut hInputCut hWidthR hFatR hCollarR hFine hPlane hTang hNativeDepth hWindow
    hWideLength hRegularMesh hArrayGap hIDis hIPair hIIn hLate hRawCore hPackWidth hShoulderMesh hFarRoom hCarrierRead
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
  have hWallRoom (j : Fin 3) : 4 * (reserve : ℤ) + (M : ℤ) ≤ B.upper j - B.lower j :=
    (by exact_mod_cast hWidthR : 4 * (reserve : ℤ) + (M : ℤ) ≤ chartFat).trans (hAmbient j)
  have hRWall (p : ↥S) : EarlyWallReserve.EligibleBox B (R p) reserve :=
    fun j => ⟨((hRCut p j).1).eligible_for_reserve (Int.ofNat_lt.mpr hFatR),
      ((hRCut p j).2).eligible_for_reserve (Int.ofNat_lt.mpr hFatR)⟩
  have hRoomR (j : Fin 3) : B.lower j + 2 * (reserve : ℤ) < B.upper j := by
    have h := hWallRoom j
    have hm := Int.ofNat_lt.mpr M.pos
    omega
  have hRInside (p : ↥S) : (R p).IsNestedIn B := fun j =>
    ⟨((hGB p j).1).trans (hRG p j).1, (hRG p j).2.1, ((hRG p j).2.2).trans (hGB p j).2.2⟩
  have hRNormal (t : Slot S level len start top) : (reserve : ℤ) < (R (own t)).upper 2 - (R (own t)).lower 2 := by
    have h := hNativeDepth t
    have hp := hPlane t
    have hNN := Int.natCast_nonneg (scale * (period : ℕ) + nativeGap)
    have hr := Int.natCast_pos.mpr hReserve
    cases hS : arrivalSide t <;> simp only [hS, Bool.false_eq_true, if_true, if_false] at h <;> omega
  have hLocalArena (z : T) : (localLayout z).arena ⊆ (⟨fun j => B.lower j + (reserve : ℤ) + 1,
      fun j => B.upper j - (reserve : ℤ) - 1⟩ : HalfOpenLatticeBox 3).finsetCells := by
    have h := ProtectedNetworkLayout.sigmaFamily_arena localLayout
      (twoSidedCohortLayout_pairwise S level len start top W order arrivalSide mesh hMesh hPairLayout)
    change layout.arena = _ at h
    intro x hx
    have hz : x ∈ layout.arena := by
      rw [h]
      exact Finset.mem_biUnion.mpr ⟨z, Finset.mem_univ _, hx⟩
    have hx' := (HalfOpenLatticeBox.mem_finsetCells_iff _ x).mp (hArena hz)
    apply (HalfOpenLatticeBox.mem_finsetCells_iff _ x).mpr
    intro j
    have he := hx' j
    have hC := Int.ofNat_lt.mpr hFatR
    change B.lower j + (chartFat : ℤ) ≤ x j ∧ x j < B.upper j - (chartFat : ℤ) at he
    change B.lower j + (reserve : ℤ) + 1 ≤ x j ∧ x j < B.upper j - (reserve : ℤ) - 1
    omega
  let shoulder := ordinaryCohortShoulderWidth period radius M collarCutoff arraySpace
  let WFloor := arraySpace + 2 * radius.toNat + (M : ℕ) + collarCutoff + 2
  have hWF : WFloor ≤ shoulder := Nat.le_mul_of_pos_right _ period.pos
  have hWS : (period : ℕ) ≤ shoulder := Nat.le_mul_of_pos_left _ (by omega)
  have hWP : (period : ℕ) ∣ shoulder := dvd_mul_left _ _
  have hWPM : (M : ℕ) ∣ shoulder := hMP.trans hWP
  have hWCut : (collarCutoff : ℤ) ≤ (shoulder : ℤ) :=
    Int.ofNat_le.mpr ((show collarCutoff ≤ WFloor from by dsimp only [WFloor]; omega).trans hWF)
  have hWideShoulder : (arraySpace : ℤ) + 2 * radius + (M : ℤ) < (shoulder : ℤ) := by
    have h : (WFloor : ℤ) ≤ (shoulder : ℤ) := Int.ofNat_le.mpr hWF
    dsimp only [WFloor] at h
    push_cast at h
    rw [Int.toNat_of_nonneg hRadius.le] at h
    have := Int.natCast_nonneg collarCutoff
    omega
  have hCutOld (z : T) : start + (lower : ℤ) ≤ z.val ∧ z.val + (upper : ℤ) ≤ top := by
    have h := hCut z
    have hp : (upper : ℤ) ≤ (paddedUpper : ℤ) := Int.ofNat_le.mpr (le_max_left _ _)
    exact ⟨h.1, by omega⟩
  have hTime (z : T) : collarCutoff ≤ (top - z.val).toNat := by
    have h := (hCut z).2
    have hCut : (collarCutoff : ℤ) ≤ (paddedUpper : ℤ) := Int.ofNat_le.mpr (le_max_right _ _)
    omega
  have choosePayload (z : T) : ∃ (_core : CohortCoreCover M minimum (core z))
      (X : PhysicalCohortArrayPattern P M movie (input z) (room z) scale arrayGap (z.val - start).toNat arrayBound),
      ∃ H : ShoulderedUpperPrimitives P M movie B z.val (top - z.val).toNat reserve
        (2 * bound) radius arraySpace (arena z) (fun p => arrayFootprint movie (X.array p) scale),
      ∀ p, let j := H.normal p
        ((max reserve arraySpace : ℕ) : ℤ) ≤ (H.box p).lower j - B.lower j ∨
        ((max reserve arraySpace : ℕ) : ℤ) ≤ B.upper j - (H.box p).upper j := by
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
    have hRoomSize (j : Fin 3) : (room z).upper j - (room z).lower j = mesh := by
      rw [hCap]
      change array z j * gridPitch mesh + 2 * (mesh : ℤ) - (array z j * gridPitch mesh + mesh) = mesh
      omega
    have hShoulderSize (j : Fin 3) : (ordinaryCohortShoulderMesh M period radius collarCutoff arraySpace maxPorts
        arrayBound reserve scale KH nativeFat regularFat regularClear nativeGap nativeDepth arrayGap : ℤ) ≤
        (room z).upper j - (room z).lower j := by
      rw [hRoomSize]
      exact Int.ofNat_le.mpr hShoulderMesh
    obtain ⟨coreCover, Y, aux, hHoles, hHolePair, hAux⟩ :=
      upperFill shoulder hWS hWP S hMax B A level len start top C W order (R ∘ own) fine q array arrivalSide plane path fineT enlargement
      arrayGap hMesh z hParts hCarrier hRead hCollar hY hZ (hRaw z) hLabels hCoreWide hMeshPer
      (fun t => hPath t.val) (fun t => hNative t.val) hRoomR (hLocalArena z)
      (fun t => hRInside (own t.val)) (fun t => hFit t.val) (fun t => hRNormal t.val)
      (by omega) (fun t => hFine t.val) (fun t => hPlane t.val)
      (fun t => hTang t.val) (fun t => hNativeDepth t.val) hWindow (fun t => hWideLength t.val)
      hRegularMesh (fun t => (hLeadApart t.val).mono (localInLayout z) (leadInTube t.val))
      (fun t u h => (hLeadPair (fun e => h (Subtype.ext e))).mono (leadInTube t.val) (leadInTube u.val))
      (cohort_localPayload_count_le S level len start top z maxPorts hMax) (hCohortNative z)
      (fun t => hIDis t.val) (fun t u h => hIPair (fun e => h (Subtype.ext e))) (fun t => hIIn t.val)
        (fun t => hLate z (own t.val)) (fun t => hRP (own t.val)) (hRawCore z) hSize
      (fun t => hNativeCut t.val) (fun t => hInputCut t.val) (fun t => hRWall (own t.val))
      ((hInside (.inl z)).trans Finset.sdiff_subset) hShoulderSize
    let atom (p : Fin Y.count) := arrayFootprint movie (Y.array p) scale
    let out (p : Fin Y.count) := paletteHalo (atom p) shoulder
    have hAtomScale (p : Fin Y.count) (j : Fin 3) : (scale : ℤ) ≤ (atom p).upper j - (atom p).lower j := by
      change (scale : ℤ) ≤ (arrayFootprint movie (Y.array p) scale).upper j - (arrayFootprint movie (Y.array p) scale).lower j
      rw [arrayFootprint_width]
      exact Int.ofNat_le.mpr (Nat.le_mul_of_pos_right _ (deleteAxisBox movie (Y.array p).tile.val j).pos)
    have hAtomWidth (p : Fin Y.count) (j : Fin 3) : 2 * radius + (M : ℤ) < (atom p).upper j - (atom p).lower j := by
      have h := Int.ofNat_le.mpr hWidthScale
      rw [Nat.cast_add, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one, Int.toNat_of_nonneg hRadius.le] at h
      exact (by omega : 2 * radius + (M : ℤ) < (scale : ℤ)).trans_le (hAtomScale p j)
    have hAtomCut (p : Fin Y.count) (j : Fin 3) : (collarCutoff : ℤ) ≤ (atom p).upper j - (atom p).lower j :=
      (Int.ofNat_le.mpr hCollarScale).trans (hAtomScale p j)
    have hOutSub (p : Fin Y.count) : (out p).finsetCells ⊆ arena z :=
      (hHoles p).finsetCells_subset.trans ((roomFit z).trans Finset.subset_union_right)
    have hOutPos (p : Fin Y.count) (j : Fin 3) : (out p).lower j < (out p).upper j := by
      have h := (Int.natCast_pos.mpr hScale).trans_le (hAtomScale p j)
      have hn := Int.natCast_nonneg shoulder
      change (atom p).lower j - (shoulder : ℤ) < (atom p).upper j + (shoulder : ℤ)
      omega
    have hRoomLocal : (room z).finsetCells ⊆ (localLayout z).arena := by
      apply ((localLayout z).roomCore_subset_innerNetwork (localCohortOutputRoom order z)).trans
      rw [← ((localLayout z).partition (Int.natCast_pos.mpr hMesh)).2]
      exact Finset.subset_union_right
    have hOutInset (p : Fin Y.count) (j : Fin 3) : B.lower j + (reserve : ℤ) ≤ (out p).lower j ∧
        (out p).upper j + (reserve : ℤ) ≤ B.upper j := by
      have h := HalfOpenLatticeBox.endpoint_bounds_of_finset_subset (hOutPos p)
        (((hHoles p).finsetCells_subset.trans hRoomLocal).trans (hLocalArena z)) j
      change B.lower j + (reserve : ℤ) + 1 ≤ (out p).lower j ∧ (out p).upper j ≤ B.upper j - (reserve : ℤ) - 1 at h
      exact ⟨by omega, by omega⟩
    let far := max reserve arraySpace
    have hFarReserve : reserve ≤ far := le_max_left _ _
    have hFarSplit (j : Fin 3) :
        2 * (far : ℤ) + 2 * ((max reserve far : ℕ) : ℤ) + (M : ℤ) ≤ B.upper j - B.lower j := by
      rw [max_eq_right hFarReserve]
      have h := hFarRoom.splitRoom j
      change 4 * (far : ℤ) + (M : ℤ) ≤ B.upper j - B.lower j at h
      omega
    have hHaloFar (p : Fin Y.count) (j : Fin 3) :
        (far : ℤ) ≤ (out p).lower j - B.lower j ∨ (far : ℤ) ≤ B.upper j - (out p).upper j := by
      apply HalfOpenLatticeBox.normalFarMargin_of_width
      have hNested := hHoles p j
      change (room z).lower j ≤ (out p).lower j ∧
        (out p).lower j ≤ (out p).upper j ∧ (out p).upper j ≤ (room z).upper j at hNested
      have hWidth := hRoomSize j
      have hAmbient := hFarRoom.haloRoom j
      change (mesh : ℤ) + 2 * (far : ℤ) ≤ _ at hAmbient
      omega
    obtain ⟨H, hFar⟩ := collarBuild B movie z.val (top - z.val).toNat reserve far rawBound ordinaryTransverse shoulder
      arraySpace (arena z) atom aux ((hInside (.inl z)).trans Finset.sdiff_subset) hOutSub hOutInset hHolePair
      hAtomCut hAtomWidth (Int.natCast_nonneg _) hWideShoulder hWCut hWPM (hTime z) hTransverse
      hTransWidth hReserve hFarReserve hFarSplit hHaloFar hAux
    have hHCount : H.count ≤ 2 * bound := by
      have hCard : Fintype.card (Fin Y.count) ≤ arrayBound := by simpa only [Fintype.card_fin] using Y.count_le
      calc
        H.count ≤ 2 * rawBound + 6 * Fintype.card (Fin Y.count) := H.count_le
        _ ≤ 2 * rawBound + 6 * arrayBound := Nat.add_le_add_left (Nat.mul_le_mul_left _ hCard) _
        _ = 2 * bound := by rw [hBound]; omega
    let X := Y.weakenGap (le_max_left arrayGap _)
    exact ⟨coreCover, X, {H with count_le := hHCount}, hFar⟩
  choose hCore X H hPrimFar using choosePayload
  have hDirectFar (d : D) (k : Fin 2) :
      ((C d).collarWidth k : ℤ) + 2 * ((max reserve arraySpace : ℕ) : ℤ) ≤
        B.upper (StartingColumnCollar.normal k) - B.lower (StartingColumnCollar.normal k) := by
    have hOwner : (own d.val).val ∈ S := (own d.val).property
    have hRoom := hFarRoom.carrierRoom _ hOwner (StartingColumnCollar.normal k)
    have hWidth : (C d).collarWidth k ≤ (C d).carrierWidth (StartingColumnCollar.normal k) := by
      fin_cases k
      · have h := (hSizes d 1).2.2
        change (C d).footprintWidth 1 + (C d).collarWidth 0 + collarMargin ≤ (C d).carrierWidth 1 at h
        exact by simpa only [StartingColumnCollar.normal] using
          (show (C d).collarWidth 0 ≤ (C d).carrierWidth 1 by omega)
      · have h := (hSizes d 2).2.2
        change (C d).footprintWidth 2 + (C d).collarWidth 1 + collarMargin ≤ (C d).carrierWidth 2 at h
        exact by simpa only [StartingColumnCollar.normal] using
          (show (C d).collarWidth 1 ≤ (C d).carrierWidth 2 by omega)
    rw [hCarrierRead] at hWidth
    have hw := Int.ofNat_le.mpr hWidth
    omega
  have hCoreUnion : Finset.univ.biUnion core = (Finset.univ.biUnion path) ∪ late :=
    actualTwoSidedCohortCores_cover W order arrivalSide mesh hMesh hPairLayout (R ∘ own) q path
  obtain ⟨hRoomDiv, hLinkDiv⟩ := commonTwoSidedCohortLayout_meshEndpoints W order arrivalSide mesh hMesh hPairLayout
  have hSeparated := commonTwoSidedCohortLayout_rooms_separated W order arrivalSide mesh hMesh hPairLayout
  have hReadRemote (t : Slot S level len start top) :
      layout.room (remote t) = placedGridRoom mesh (q t) ∧ layout.roomCore (remote t) = placedGridCore mesh (q t) := by
    have h := commonTwoSidedCohortLayout_nativeRoom (side := arrivalSide) hLabels mesh hMesh hPairLayout t
    exact ⟨h.1, h.2.1⟩
  obtain ⟨ports, inventory, streams, hWidth, hStreamPair, hAtoms, hAllAtoms, hProvenance, hProtected, hSource, hClearPhysical, hPositive⟩ :=
    compile packetGap receiverDepth chartFat hgQ hfQ S B start height level len anchor side f L
    stationaryBoxes stationaryActual bound clear collarMargin reserve arrayBound arrayGap arraySpace hMeet hParts hCarrier hCarrierFit
    hStat hStatClear hPer hMargins hScale hHeight hClear C core path omitted room R guardBoxes mesh hMesh layout q
    arrivalSide remote receive X hRead hDirectFit hFoot hSizes hCutOld hApart roomFit hCore H hPrimFar hDirectFar hCollarR hInside hPair
    hCoreUnion hOmit hFinal hRaw hMeshFat hAmbient hRCut hSCut hRG hGB hStatIn hRP hSP hRNonspan hSNonspan
    hGuard hSS hRS hArena hRoomDiv (fun e j => (hLinkDiv e j).2.2) hRHalo hSHalo hSeparated hOwn hReadRemote hFit
    hLength hTubeIn hLeadApart hLeadStat hLeadPair hQCount hNativeCount hOmitFit hSep hDepth hRequired hFar
    hActual hInterior hGuardGeom
  have hDirectCount : Fintype.card D ≤ Fintype.card (Slot S level len start top) := by
    change Fintype.card ↥(startingCollarSlots S level len start top) ≤ _
    simpa only [Fintype.card_coe, Finset.card_univ, startingCollarSlots] using
      (Finset.card_filter_le (s := (Finset.univ : Finset (Slot S level len start top)))
        (p := fun t => t.val.2 = false ∧ eventMode S level len start top t.val.1 = .startingParked))
  have hPortCount : streams.count ≤ 4 * maxPorts * max (2 * bound) 2 := by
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
  exact ⟨X, H, ports, inventory, streams, hPortCount, hArrayCount, hWidth, hStreamPair, hAtoms,
    hAllAtoms, hProvenance, hProtected, hSource, hClearPhysical, hPositive⟩

end ContinuousRectangleTilings.LiteralCohortTags
