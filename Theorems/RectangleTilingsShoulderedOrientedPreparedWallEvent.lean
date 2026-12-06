import Theorems.RectangleTilingsShoulderedUniformWallActualGuardedEvent
import Theorems.RectangleTilingsOrientedActualEventInputs
import Theorems.RectangleTilingsReflectedWallEvent
import Theorems.RectangleTilingsWallActualNativeEventCertificates
import Theorems.RectangleTilingsUniformRealizedScheduledEvent
import Theorems.RectangleTilingsActualNativeEventCertificates
import Theorems.RectangleTilingsWallEventSourceOrder

/-! Construct the microscopic native inputs inside the uniform actual scheduled event. -/
set_option autoImplicit false
set_option maxHeartbeats 14000000
set_option maxRecDepth 22500
noncomputable section

namespace ContinuousRectangleTilings.LiteralCohortTags

open ProjectedArray RectilinearNetworkSkeleton PrivateCohortComb

private abbrev orientedWallPreparedStatement (P : Finset (Box 4)) (movie : Fin 4) (sourceFirst : Bool) : Prop :=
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
      ∀ {ι σ κ J : Type} [DecidableEq ι] [Fintype σ] [Fintype J]
        (ambient : HalfOpenLatticeBox 4) (I : Finset ι) (original : ι → HalfOpenLatticeBox 4)
        (kind : ι → DirectionalHoleKind movie)
        (bottomGap topGap length gap countBound maxWidth oldExpansion oldA oldK : ℕ)
        (S₀ : ScheduledDirectionalMovie P ambient I original movie M kind bottomGap topGap length gap countBound
          maxWidth oldExpansion oldA oldK)
        (realized : ScheduledMovieRealization S₀)
        (C₀ : Finset (PhysicalMovieEvent ι)) (_hC₀ : C₀ ∈ S₀.ordered)
        (sub : EventInterval) (_hSub : (S₀.band C₀).lower ≤ sub.lower ∧ sub.upper ≤ (S₀.band C₀).upper)
        (_hSubPos : sub.lower < sub.upper) (reverse : Bool)
        (physicalMinimum physicalClearance : ℕ)
        (_hGeom : ∀ i ∈ I, DirectionalHoleAdmissible ambient (original i) movie M physicalMinimum
          maxWidth physicalClearance (kind i))
        (_hRawPhysical : (I : Set ι).PairwiseDisjoint fun p => (original p).finsetCells)
        (_hGlobal : finiteRegionCharge P (ambient.finsetCells \ realized.rawPhysical) = 0)
        (held : ArrayBoundary P movie scale) (clipIndex : Finset κ) (clips : κ → PeriodicMovieClip M movie)
        (side : ι → Fin 3 → Bool) (L : ι → Fin 3 → ℕ)
        (stationaryBoxes : σ → HalfOpenLatticeBox 3) (stationaryActual : σ → Finset (Site 3))
        (clear collarMargin arrayGap stationaryGuard : ℕ),
      let S := regularPhysicalMovieBandInventory I original movie kind sub
      let B := projectedLatticeBox ambient movie
      let start := sub.lower
      let height := sub.width
      let top := start + (height : ℤ)
      let center := sub.lower + sub.upper
      let len (p : ι) := ((original p).upper movie - (original p).lower movie).toNat
      let level (p : ι) := if reverse then center - ((original p).lower movie + (len p : ℤ)) else (original p).lower movie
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
      reserve < physicalClearance → I.card ≤ maxPorts → Fintype.card σ ≤ stationaryBound →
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
        (omitted : ↥S → Finset (Site 3))
        (R guardBoxes : ↥S → HalfOpenLatticeBox 3)
        (enlargement : ℕ)
        (W : ∀ z, TwoSidedCohortComb (CohortSize S level len start top z))
        (order : ∀ z, Fin (CohortSize S level len start top z + 1) ≃
          ↥(cohortCombMembers S level len start top z))
        (fine q : Slot S level len start top → Site 3) (arrivalSide : Slot S level len start top → Bool)
        (plane : Slot S level len start top → ℤ) (array : T → Site 3)
        (banned : Fin 3 → Finset ℤ) (minSpan turnMargin extra : ℕ)
        (cut : Slot S level len start top → ℤ) (nativePlane : ↥S → ℤ),
      let own := eventOwner S level len start top
      let dir := LiteralCohortTags.axis S level len start top
      ∀ (native : ∀ t : Slot S level len start top,
        FixedApertureBentExit J banned fineT pad minSpan turnMargin extra
          (Fbox (own t).val) (f (own t).val) (L (own t).val) (side (own t).val) (dir t) (cut t)),
      let mesh := wideNativeGridScale fineT enlargement
      let wing := wideNativeGridWing fineT enlargement
      ∀ (hMesh : 0 < mesh)
        (hPairLayout : Pairwise fun z u => Disjoint ((W z).physical mesh hMesh).arena ((W u).physical mesh hMesh).arena)
        (receive : ∀ p, ProjectedReceiverSite (deleteAxisPalette P movie) M scale K packetGap receiverDepth (R p) (omitted p)),
      let localLayout := twoSidedCohortLayout S level len start top W order arrivalSide mesh hMesh
      let layout := commonTwoSidedCohortLayout S level len start top W order arrivalSide mesh hMesh hPairLayout
      let _remote := cohortNativeRoom S level len start top order
      let room (z : T) := (localLayout z).roomCore (localCohortOutputRoom order z)
      let path (t : Slot S level len start top) := (native t).nativePathCore (R (own t)) wing (nativePlane (own t))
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
      4 * reserve + (M : ℕ) ≤ chartFat → reserve < chartFat → reserve ≤ collarMargin →
      (∀ p j, if side p.val j then B.lower j + (chartFat : ℤ) ≤ (guardBoxes p).lower j
        else (guardBoxes p).upper j + (chartFat : ℤ) ≤ B.upper j) →
      (∀ p t, ((A p.val).terminalBoxes t).IsNestedIn (R p)) →
      (∀ t, (reserve : ℤ) < cut t) →
      (∀ i, let v := own i.val
        C i = ⟨anchor v.val, side v.val, f v.val, L v.val, (C i).collarWidth, (C i).extensionWidth⟩) →
      max (nativeFat + 2 * reserve) minimum ≤ pad → max (nativeFat + 2 * reserve) minimum ≤ turnMargin →
      (∀ v : ↥S, ∀ j, max (nativeFat + 2 * reserve) minimum ≤ f v.val j ∧ f v.val j + max (nativeFat + 2 * reserve) minimum ≤ L v.val j) →
      (∀ t, max (nativeFat + 2 * reserve) minimum ≤ (native t).native.span) →
      (∀ t, fine t = (native t).far ∧ arrivalSide t = side (own t).val 2 ∧ plane t = nativePlane (own t)) →
      let Jv (v : ↥S) := ↥(nativeNodeSlots S level len start top v)
      let Y (v : ↥S) (t : Jv v) := transportNativeOwnerExit (owner := own)
        (F := fun u => Fbox u.val) (f := fun u => f u.val) (L := fun u => L u.val) (s := fun u => side u.val)
        native (t := t.val) (v := v) ((mem_nativeNodeSlots S level len start top).mp t.property)
      let old (v : ↥S) := ((eventMode S level len start top v.val).nativeObstacle (anchor v.val)
        (side v.val) (f v.val) (L v.val) : Set (Site 3)) ∪
        {x | ∃ t : Jv v, x ∈ (Y v t).native.bentTrackCells (Y v t).far (openCornerTurnAxis (dir t.val))}
      let before (v : ↥S) := nativeBeforeLanding (R v) (side v.val 2) (nativePlane v)
      (∀ v x, x ∈ old v → if side v.val 2 then nativePlane v ≤ x 2 else x 2 < nativePlane v) →
      (∀ v (t : Jv v), Disjoint (nativeDeliveryCollar (before v) fineT (Y v t).far (side v.val 2)).cells (old v)) →
      (∀ v (t : Jv v), ((max (nativeFat + 2 * reserve) minimum : ℕ) : ℤ) ≤
        (nativeDeliveryEnd (before v) fineT (Y v t).far (side v.val 2)).2 -
          (nativeDeliveryEnd (before v) fineT (Y v t).far (side v.val 2)).1) →
      (∀ v, if side v.val 2 then ((max (nativeFat + 2 * reserve) minimum : ℕ) : ℤ) ≤ nativePlane v - (R v).lower 2
        else ((max (nativeFat + 2 * reserve) minimum : ℕ) : ℤ) ≤ (R v).upper 2 - nativePlane v) →
      (∀ i, f (own i.val).val 1 + (C i).collarWidth 0 + (nativeFat + 2 * reserve) ≤ L (own i.val).val 1) →
      (∀ i, f (own i.val).val 2 + (C i).collarWidth 1 + (nativeFat + 2 * reserve) ≤ L (own i.val).val 2) →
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
      ordinaryCohortShoulderMesh M period radius collarCutoff stationaryGuard maxPorts arrayBound reserve scale KH
        nativeFat regularFat regularClear nativeGap nativeDepth arrayGap ≤ mesh →
      OrdinaryFarRoom B M reserve stationaryGuard mesh S L →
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
        (2 * bound) radius stationaryGuard (arena z) (fun p => arrayFootprint movie ((X z).array p) scale),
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
        (∀ t, EventStreamProtectionWithFar B movie (streams.box t) (streams.normal t) reserve stationaryGuard guard) ∧
        (∀ t,
          (∃ z p, let j := (H z).normal p
            streams.normal t = movie.succAbove j ∧
            ((H z).box p).lower j ≤ (streams.box t).lower (movie.succAbove j) ∧
            (streams.box t).upper (movie.succAbove j) ≤ ((H z).box p).upper j ∧
            (streams.box t).lower (movie.succAbove j) ≡ ((H z).box p).lower j [ZMOD (M : ℤ)] ∧
            (streams.footprint t).finsetCells ⊆ arena z \ arrays z ∧
            (∀ q, (streams.footprint t).SeparatedBy (arrayFootprint movie ((X z).array q) scale) (stationaryGuard : ℤ))) ∨
          (∃ (d : D) (k : Fin 2), let j := StartingColumnCollar.normal k
            streams.normal t = movie.succAbove j ∧
            (streams.box t).lower (movie.succAbove j) = ((C d).face k).lower j ∧
            (streams.box t).upper (movie.succAbove j) = ((C d).face k).upper j ∧
            (streams.footprint t).finsetCells ⊆ (C d).directBase ∧
            (streams.footprint t).SeparatedBy (C d).original.footprint (clear : ℤ))) ∧
        Disjoint ports (if reverse then reflectRegion movie center physical else physical) ∧
        (if reverse then
          let R := streams.reflect center
          let incoming := inventory.reflectHeight height
          center - top = start ∧
          (∀ z j, (((X z).array j).tile, ((X z).array j).anchor) ∈ incoming.carriers ∧
            incoming.atom (((X z).array j).tile, ((X z).array j).anchor) =
              { (X z).array j with height := height - ((X z).array j).height }) ∧
          (∀ p ∈ incoming.carriers, ∃ z j, incoming.atom p =
            { (X z).array j with height := height - ((X z).array j).height }) ∧
          (∀ t j, j ≠ R.normal t → (width : ℤ) ≤ (R.box t).upper j - (R.box t).lower j) ∧
          (Pairwise fun t u => (R.footprint t).SeparatedBy (R.footprint u) guard) ∧
          (∀ t, EventStreamProtectionWithFar B movie (R.box t) (R.normal t) reserve stationaryGuard guard) ∧
          (∀ t, ∃! c : T ⊕ D,
            (R.box t).upper movie ≤ center - (Sum.elim Subtype.val (fun u => (slotCut S level len start top u.val).val) c) ∧
            (R.footprint t).finsetCells ⊆ Sum.elim (fun z => arena z \ arrays z) direct c) ∧
          PositiveArrayStage B.finsetCells (inventory.reflectHeight height) (ArrayBoundary.empty P movie scale)
            (physical ∪ reflectRegion movie center ports) start height
        else
          PositiveArrayStage B.finsetCells (ArrayBoundary.empty P movie scale) inventory
            (physical ∪ ports) start height))

/-- The exact native paths of the prepared observed F and G tracks
supply the small charts inside this same positive event. No positive
Q or H fill is part of the input. -/
theorem exists_uniformShoulderedOrientedWallPreparedRealizedEvent_sourceCountsFirst_four {P : Finset (Box 4)}
    (hP : TwoAxisCondition P) (movie : Fin 4) : orientedWallPreparedStatement P movie true := by
  classical
  obtain ⟨Dq, hDq, solve⟩ := exists_uniformShoulderedWallActualGuardedEvent_sourceCountsFirst_four hP movie
  refine ⟨Dq, hDq, fun M hM hDM floor => ?_⟩
  obtain ⟨width, hWide, hFloor, solve⟩ := solve M hM hDM floor
  refine ⟨width, hWide, hFloor, fun guard hg => ?_⟩
  obtain ⟨qMinimum, hQM, minimum, lower, upper, ordinaryTime, ordinaryTransverse, aperture, radius, collarCutoff, need,
    hMin, hLo, hUp, hOrd, hTransverse, hAperture, hRadius, hTransWidth, hNeed, hNeedEq,
    c, d, period, hCD, hc, hd, hMP, hPeriod, solve⟩ := solve guard hg
  refine ⟨qMinimum, hQM, minimum, lower, upper, ordinaryTime, ordinaryTransverse, aperture, radius, collarCutoff, need,
    hMin, hLo, hUp, hOrd, hTransverse, hAperture, hRadius, hTransWidth, hNeed, hNeedEq, c, d, period, hCD, hc, hd, hMP, hPeriod,
    fun reserve hR hr scaleFloor => ?_⟩
  obtain ⟨scale, hScale, hScaleFloor, hQScale, hPhase, hMPhase,
    KH, nativeFat, nativeClear, hNativeFat, hNativeClear, solve⟩ := solve reserve hR hr scaleFloor
  refine ⟨scale, hScale, hScaleFloor, hQScale, hPhase, hMPhase, KH, nativeFat, nativeClear,
    hNativeFat, hNativeClear, fun K baseFat basePad baseOpening => ?_⟩
  obtain ⟨nativeAperture, pad, fineT, opening, hAp2, hFat, hPad, hApPad, hPadT,
    hPT, hMT, hOpening, hOpenFit, enlarge, solve⟩ := solve K baseFat basePad baseOpening
  refine ⟨nativeAperture, pad, fineT, opening, hAp2, hFat, hPad, hApPad, hPadT, hPT, hMT, hOpening,
    hOpenFit, enlarge, fun maxPorts => ?_⟩
  obtain ⟨arrayBound, regularFat, regularClear, hRegularFat, hRegularClear, sourceBound, solve⟩ := solve maxPorts
  refine ⟨arrayBound, regularFat, regularClear, hRegularFat, hRegularClear, sourceBound, fun stationaryBound => ?_⟩
  obtain ⟨qFat, qClear, hQFat, hQClear, solve⟩ := solve stationaryBound
  refine ⟨qFat, qClear, hQFat, hQClear, ?_⟩
  intro packetGap receiverDepth chartFat nativeGap nativeDepth hgQ hfQ hgN hgR hDep
  let bound := sourceBound nativeGap nativeDepth
  have solve := @solve packetGap receiverDepth chartFat nativeGap nativeDepth hgQ hfQ hgN hgR hDep
  intro ι σ κ J _ _ _ ambient I original kind bottomGap topGap length gap countBound maxWidth oldExpansion oldA oldK
    S₀ realized C₀ hC₀ sub hSub hSubPos reverse physicalMinimum physicalClearance hGeom hRawPhysical hGlobal
    held clipIndex clips side L stationaryBoxes stationaryActual clear collarMargin arrayGap stationaryGuard
    S B start height top center len level Fbox f anchor lanes stationary T D A F carrier parked physical
    hClearanceR hMax hStatCount hStation hClipPair hHistoryDis hHistory hCarrier hCarrierFit hStat hStatClear hPer hMargins
    hHeight hClear C omitted R guardBoxes enlargement W order fine q arrivalSide plane array banned minSpan turnMargin
    extra cut nativePlane own dir native mesh wing hMesh hPairLayout receive localLayout layout remote room path
    tube lead late lateAt core input arena direct Q slotInput raw
    hRead hDirectFit hFoot hSizes hCut hApart hInside hPair hOmit
    hMeshFat hAmbient hRCut hSCut hRG hGB hStatIn hRP hSP hRNonspan hSNonspan hGuard hSS hRS hArena hRHalo
    hSHalo hOwn hFit hLength hTubeIn hLeadApart hLeadStat hLeadPair hOmitFit hSep hDepth hRequired hFar
    hLabels hCoreWide hMeshPer hWidthR hFatR hCollarR hGuardReserve hTermNest hTurnCut hCEq hWidthPad hTurn hSourceWidths hSpan hReadNative Jv Y old before
    hOld hBaseline hColDepth hLandDepth hCY hCZ hFine hPlane hTang hNativeDepth hWindow hWideLength hRegularMesh
    hArrayGap hIDis hIPair hIIn hLate hRawCore hPackWidth hShoulderMesh hFarRoom hActual hInterior hGuardGeom
  have hNear (v : ↥S) : ∀ j, if side v.val j then anchor v.val j = B.upper j ∨ anchor v.val j < B.upper j - (reserve : ℤ)
      else anchor v.val j = B.lower j ∨ B.lower j + (reserve : ℤ) < anchor v.val j := by
    apply openCornerAnchor.reserveNear_of_wallMargins B (Fbox v.val) (side v.val) reserve physicalClearance
      (Int.ofNat_lt.mpr hClearanceR)
    intro j
    obtain ⟨⟨hp, _⟩, hk⟩ := (mem_regularPhysicalMovieBandInventory I original movie kind sub v.val).mp v.property
    have h := (hGeom v.val hp).boundary_gaps (movie.succAbove j)
    cases he : kind v.val with
    | bounded => simpa only [DirectionalHoleKind.requiredGap, he, Fin.succAbove_ne, if_false] using h
    | movieLong => simpa only [DirectionalHoleKind.requiredGap, he, Fin.succAbove_ne, if_false] using h
    | baseRun i hi => simp [he, DirectionalHoleKind.isBaseRun] at hk
  have hFarAll (v : ↥S) (j : Fin 3) : if side v.val j then B.lower j + (reserve : ℤ) < (R v).lower j
      else (R v).upper j < B.upper j - (reserve : ℤ) := by
    have h := hGuardReserve v j
    have hn := hRG v j
    have hc := Int.ofNat_lt.mpr hFatR
    cases e : side v.val j <;> simp only [e, Bool.false_eq_true, if_false, if_true] at h ⊢ <;> omega
  have hBoxInside (v : ↥S) : (R v).IsNestedIn B := fun j =>
    ⟨(hGB v j).1.trans (hRG v j).1, (hRG v j).2.1, (hRG v j).2.2.trans (hGB v j).2.2⟩
  have hMeshR : reserve < mesh := hFatR.trans_le hMeshFat
  have hLandT (t : Slot S level len start top) (j : Fin 3) (hj : j ≠ 2) :
      let S := nativeLandingRoom (R (own t)) fineT wing (native t).far (side (own t).val 2) (nativePlane (own t))
      B.lower j + (reserve : ℤ) < S.lower j ∧ S.upper j < B.upper j - (reserve : ℤ) := by
    have ⟨hf, hs, hp⟩ := hReadNative t
    intro V
    exact nativeWideLanding_tangents_inset B (R (own t)) fineT enlargement (native t).far (q t)
      (side (own t).val 2) (nativePlane (own t)) reserve (Int.ofNat_lt.mpr hMeshR) (hBoxInside (own t))
      (fun j' hj' => hf ▸ hFine t j' hj') (hFit t) j hj
  have hResFat : reserve < nativeFat + 2 * reserve := by omega
  have allCertificates (t : Slot S level len start top) :
      Nonempty (CohortCoreCover M minimum (path t)) ∧
        ∃ N : NativeAuxiliaryBranch (nativeFat + 2 * reserve) (slotInput t) (path t)
          (nativeLandingRoom (R (own t)) fineT wing (fine t) (arrivalSide t) (plane t)),
          (∀ p, EarlyWallReserve.EligibleBox B (N.chart.cell p) reserve) ∧
          ∀ p, EarlyWallReserve.EligibleBox B (N.inputChart.box p) reserve := by
    have h := exists_wallActualNativeEventPathCertificates S level len start top B (fun v => Fbox v.val) R
      (fun v => f v.val) (fun v => L v.val) (fun v => side v.val) banned fineT pad minSpan turnMargin extra cut
      native A C M (nativeFat + 2 * reserve) minimum wing reserve nativePlane
      (fun _ => rfl) hCEq hMT (wideNativeGridWing_period enlargement hMT)
      (hWidthPad.trans hPadT) hWidthPad hSourceWidths hTurn hSpan hOld hBaseline hColDepth hLandDepth hCY hCZ
      hResFat hTurnCut hNear hFarAll hLandT hTermNest (fun p => Finset.subset_union_right.trans (hIIn p)) t
    refine ⟨h.1, ?_⟩
    obtain ⟨hf, hs, hp⟩ := hReadNative t
    rw [hf, hs, hp]
    exact h.2
  have hPath (t : Slot S level len start top) : CohortCoreCover M minimum (path t) :=
    Classical.choice (allCertificates t).1
  choose hNative hNativeCut hInputCut using fun t => (allCertificates t).2

  obtain ⟨_, hParts, hMeet, hFinal, hRaw, hPhysical⟩ :=
    realized.uniformEventInputs_from_orientedActualSubband hP hM hRawPhysical hGlobal C₀ hC₀ sub hSub hSubPos
      physicalMinimum physicalClearance hGeom held clipIndex clips side L reverse hPer hCarrier hClipPair hHistoryDis hHistory
  have hSMax : S.card ≤ maxPorts := (regularPhysicalMovieBandInventory_card_le I original movie kind sub).trans hMax
  have hFinal' : finiteRegionCharge Q (B.finsetCells \ parked) = 0 := by
    change finiteRegionCharge Q (B.finsetCells \ ((parkedBandPorts S start height level len).biUnion F ∪ stationary)) = 0
    rw [hStation]
    exact hFinal
  obtain ⟨X, H, ports, inventory, streams, hCount, hACount, hWidths, hD, hAtoms, hAllAtoms, hProvenance, hProtected, hSource, hClearPhysical, hs⟩ :=
    solve S B start height level len anchor side f L stationaryBoxes stationaryActual clear collarMargin arrayGap stationaryGuard
      hSMax hStatCount hMeet hParts hCarrier hCarrierFit hStat hStatClear hPer hMargins hHeight hClear
      C path omitted R guardBoxes enlargement W order fine q arrivalSide plane array hMesh hPairLayout receive
      hRead hDirectFit hFoot hSizes hCut hApart hInside hPair hOmit hFinal' hRaw
      hMeshFat hAmbient hRCut hSCut hRG hGB hStatIn hRP hSP hRNonspan hSNonspan hGuard hSS hRS hArena hRHalo
      hSHalo hOwn hFit hLength hTubeIn hLeadApart hLeadStat hLeadPair hOmitFit hSep hDepth hRequired hFar
      hLabels hCoreWide hMeshPer hPath hNative hNativeCut hInputCut hWidthR hFatR hCollarR hFine hPlane hTang hNativeDepth hWindow hWideLength hRegularMesh
      hArrayGap hIDis hIPair hIIn hLate hRawCore hPackWidth hShoulderMesh hFarRoom
      (fun d j => congrArg (fun C : StartingColumnCollar => C.carrierWidth j) (hCEq d))
      hActual hInterior hGuardGeom
  have hEq : physicalBandPunctures S movie start height level len F ∪
      extrudedRegion movie start height stationary =
      (if reverse then reflectRegion movie center physical else physical) := by
    rw [hStation]
    exact hPhysical
  have hStage : PositiveArrayStage B.finsetCells (ArrayBoundary.empty P movie scale) inventory
      ((if reverse then reflectRegion movie center physical else physical) ∪ ports) start height := hEq ▸ hs
  refine ⟨X, H, ports, inventory, streams, hCount, hACount, hWidths, hD, hAtoms, hAllAtoms,
    hProvenance, hProtected, hSource, hEq ▸ hClearPhysical, ?_⟩
  split
  · rename_i hr
    rw [if_pos hr] at hStage
    obtain ⟨hW, hP, hPr, hO, hT⟩ := hStage.reflect_wallCompiledEvent streams center guard hWidths hD (fun t => (hProtected t).1)
      (Sum.elim Subtype.val (fun u : D => (slotCut S level len start top u.val).val))
      (Sum.elim (fun z => arena z \ (X z).region) direct) hProvenance
    have hCenter : center - (start + (height : ℤ)) = start := by
      have h := sub.width_cast
      dsimp only [center, start, height]
      omega
    refine ⟨hCenter, ?_, ?_, hW, hP, (fun t => ⟨hPr t, (hProtected t).2.reflect_movie center (streams.normal_ne t)⟩), hO, by simpa only [reflectRegion_involutive, hCenter] using hT⟩
    · intro z j
      obtain ⟨hr, he⟩ := hAtoms z j
      exact ⟨hr, congrArg (fun a : Atom P => { a with height := height - a.height }) he⟩
    · intro p hp
      obtain ⟨z, j, he⟩ := hAllAtoms p hp
      exact ⟨z, j, congrArg (fun a : Atom P => { a with height := height - a.height }) he⟩
  · rename_i hr
    rw [if_neg hr] at hStage
    exact hStage

/-- The same event certificate with the original parameter order. -/
theorem exists_uniformShoulderedOrientedWallPreparedRealizedEvent_four {P : Finset (Box 4)}
    (hP : TwoAxisCondition P) (movie : Fin 4) : orientedWallPreparedStatement P movie false := by
  classical
  obtain ⟨Dq, hDq, solve⟩ := exists_uniformShoulderedOrientedWallPreparedRealizedEvent_sourceCountsFirst_four hP movie
  refine ⟨Dq, hDq, fun M hM hDM floor => ?_⟩
  obtain ⟨width, hWide, hFloor, solve⟩ := solve M hM hDM floor
  refine ⟨width, hWide, hFloor, fun guard hg => ?_⟩
  obtain ⟨qMinimum, hQM, minimum, lower, upper, ordinaryTime, ordinaryTransverse, aperture, radius, collarCutoff, need,
    hMin, hLo, hUp, hOrd, hTransverse, hAperture, hRadius, hTransWidth, hNeed, hNeedEq,
    c, d, period, hCD, hc, hd, hMP, hPeriod, solve⟩ := solve guard hg
  refine ⟨qMinimum, hQM, minimum, lower, upper, ordinaryTime, ordinaryTransverse, aperture, radius, collarCutoff, need,
    hMin, hLo, hUp, hOrd, hTransverse, hAperture, hRadius, hTransWidth, hNeed, hNeedEq, c, d, period, hCD, hc, hd, hMP, hPeriod,
    fun reserve hR hr scaleFloor => ?_⟩
  obtain ⟨scale, hScale, hScaleFloor, hQScale, hPhase, hMPhase,
    KH, nativeFat, nativeClear, hNativeFat, hNativeClear, solve⟩ := solve reserve hR hr scaleFloor
  refine ⟨scale, hScale, hScaleFloor, hQScale, hPhase, hMPhase, KH, nativeFat, nativeClear,
    hNativeFat, hNativeClear, fun K baseFat basePad baseOpening => ?_⟩
  obtain ⟨nativeAperture, pad, fineT, opening, hAp2, hFat, hPad, hApPad, hPadT,
    hPT, hMT, hOpening, hOpenFit, enlarge, solve⟩ := solve K baseFat basePad baseOpening
  refine ⟨nativeAperture, pad, fineT, opening, hAp2, hFat, hPad, hApPad, hPadT, hPT, hMT, hOpening,
    hOpenFit, enlarge, fun maxPorts => ?_⟩
  exact WallEventSourceOrder.to_legacy (by intro _ _ _ _ applyRule cert; exact applyRule cert) (solve maxPorts)

end ContinuousRectangleTilings.LiteralCohortTags
