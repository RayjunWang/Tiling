import Theorems.RectangleTilingsShoulderedSelectedPreparedWallEvent
import Theorems.RectangleTilingsActualReceiverAtlasBridge
import Theorems.RectangleTilingsSelectedEventBodyGeometry
import Theorems.RectangleTilingsSelectedLateAtlasGeometry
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

private abbrev jointWallStatement (P : Finset (Box 4)) (movie : Fin 4) (sourceFirst : Bool) : Prop :=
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
    ∃ periodicFat K receiverAperture receiverClear : ℕ, 2 ≤ receiverAperture ∧ 0 < receiverClear ∧
    ∀ baseFat basePad baseOpening : ℕ, ∃ nativeAperture pad fineT opening : ℕ,
      2 ≤ nativeAperture ∧ baseFat ≤ nativeAperture ∧ basePad ≤ pad ∧ nativeAperture ≤ pad ∧ pad ≤ fineT ∧
      (period : ℕ) ∣ fineT ∧ (M : ℕ) ∣ fineT ∧ baseOpening ≤ opening ∧ 14 * fineT + 3 * pad ≤ opening ∧
      (∀ requested : ℕ, ∃ enlargement : ℕ,
        requested ≤ wideNativeGridScale fineT enlargement ∧ requested ≤ wideNativeGridWing fineT enlargement ∧
        (period : ℕ) ∣ wideNativeGridScale fineT enlargement ∧ (period : ℕ) ∣ wideNativeGridWing fineT enlargement ∧
        (M : ℕ) ∣ wideNativeGridScale fineT enlargement ∧ (M : ℕ) ∣ wideNativeGridWing fineT enlargement) ∧
    ∀ maxPorts : ℕ,
    WallEventSourceOrder sourceFirst nativeClear (scale * (period : ℕ))
      (fun gap depth next => receiverClear ≤ gap → scale * M + gap ≤ depth → next)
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
      (M : ℕ) ∣ height → (guard : ℤ) ≤ clear → stationaryGuard ≤ clear → 0 < physicalMinimum →
      ∀ (guardBoxes : ↥S → HalfOpenLatticeBox 3)
        (enlargement outerDepth nodeAperture slack landingDepth margin : ℕ) (growth : ℤ)
        (coarse : Slot S level len start top → Site 3)
        (banned : Fin 3 → Finset ℤ) (minSpan turnMargin extra : ℕ) (cut : Slot S level len start top → ℤ),
      let own := eventOwner S level len start top
      let dir := LiteralCohortTags.axis S level len start top
      let mesh := wideNativeGridScale fineT enlargement
      let wing := wideNativeGridWing fineT enlargement
      let travel := extra + 4 * fineT + landingDepth
      let required := ((((32 * 32) ^ 3 + 54) * projectedOutletWindowWidth M scale K packetGap : ℕ) : ℤ)
      ∀ (native : ∀ t : Slot S level len start top,
        FixedApertureBentExit J banned fineT pad minSpan turnMargin extra
          (Fbox (own t).val) (f (own t).val) (L (own t).val) (side (own t).val) (dir t) (cut t)),
      receiverAperture ≤ nodeAperture → nodeAperture ≤ fineT → nodeAperture ≤ pad → 0 < minSpan → 0 < turnMargin →
      (∀ v : ↥S, ∀ j, nodeAperture ≤ f v.val j ∧ f v.val j + nodeAperture ≤ L v.val j) →
      (∀ t, nodeAperture ≤ (native t).native.span) →
      (∀ t, let v := own t
        let r := (openCornerReach (f v.val) (L v.val) (openCornerTurnAxis (dir t)) : ℤ)
        r + (nodeAperture : ℤ) ≤ cut t ∧ cut t + (native t).turn + 3 * (fineT : ℤ) ≤ r + extra) →
      (∀ t j, j ≠ (2 : Fin 3) → let v := own t
        let r := (openCornerReach (f v.val) (L v.val) j : ℤ)
        let z := if j = dir t then r + ((native t).native.span : ℤ) else cut t + ((native t).turn : ℤ)
        r + (nodeAperture : ℤ) + wing ≤ z + (fineT : ℤ) ∧
          z + 2 * (fineT : ℤ) + wing + nodeAperture ≤ r + extra) →
      (∀ t j, j ≠ (2 : Fin 3) → (native t).far j = wideNativeFineLabel enlargement (coarse t j) ∧ (native t).far j ∉ banned j) →
      (∀ j ≠ (2 : Fin 3), Function.Injective fun t => coarse t j) →
      (∀ j, blockedCohortMeshLabels (Finset.univ : Finset ↥S) (fun v => Fbox v.val) fineT j ⊆ banned j) →
      required < (margin : ℤ) → required < (chartFat : ℤ) → scale * M + packetGap ≤ landingDepth →
      margin ≤ landingDepth → mesh ≤ margin →
      (∀ v : ↥S, ∀ j ≠ (2 : Fin 3), (margin : ℤ) ≤ (openCornerReach (f v.val) (L v.val) j : ℤ)) →
      (∀ v : ↥S, ∀ j, let g := openCornerAmbientLo (anchor v.val) (side v.val) (guardBoxes v) j
        (g = 0 ∧ openCornerAmbientLo (anchor v.val) (side v.val) B j = 0) ∨
          g ≤ -(nodeAperture : ℤ) - (mesh : ℤ)) →
      (∀ v : ↥S, ∀ j, (openCornerReach (f v.val) (L v.val) j : ℤ) + travel + (nodeAperture : ℤ) + mesh +
        (if j = 2 then (outerDepth : ℤ) else 0) ≤ openCornerAmbientHi (anchor v.val) (side v.val) (guardBoxes v) j) →
      (∀ i : D, ∀ j, periodicFat ≤ f (own i.val).val j) →
      (∀ i : D, ∀ j, f (own i.val).val j + max stationaryGuard (max periodicFat (need clear j)) +
        endpointAvoidanceWidth 24 M receiverAperture + (nodeAperture + slack) ≤ L (own i.val).val j) →
      (∀ i : D, ∀ j, max aperture collarMargin ≤ f (own i.val).val j) →
      collarMargin ≤ slack → nativeFat + 2 * reserve ≤ slack →
      guard ≤ (nodeAperture : ℤ) → guard ≤ (slack : ℤ) → wing ≤ minSpan →
      max (nativeFat + 2 * reserve) minimum ≤ nodeAperture →
      max (nativeFat + 2 * reserve) minimum ≤ turnMargin →
      (∀ t, (reserve : ℤ) < cut t) →
      scale * period + nativeGap + 2 * reserve ≤ landingDepth →
      chartFat ≤ margin → growth + (chartFat : ℤ) ≤ (physicalClearance : ℤ) →
      (∀ v, (Fbox v.val).IsNestedIn (guardBoxes v)) → (∀ v, (guardBoxes v).IsNestedIn B) →
      (∀ v j, IsCoarseAtlasCut B 0 mesh nodeAperture j ((guardBoxes v).lower j) ∧
        IsCoarseAtlasCut B 0 mesh nodeAperture j ((guardBoxes v).upper j)) →
      (∀ v j, if side v.val j then B.lower j + (nodeAperture : ℤ) ≤ (guardBoxes v).lower j
        else (guardBoxes v).upper j + (nodeAperture : ℤ) ≤ B.upper j) →
      (∀ v j, (if side v.val j then (guardBoxes v).upper j = B.upper j else (guardBoxes v).lower j = B.lower j) →
        openCornerAmbientLo (anchor v.val) (side v.val) (guardBoxes v) j = 0) →
      (∀ v j, (Fbox v.val).lower j - (guardBoxes v).lower j ≤ growth ∧
        (guardBoxes v).upper j - (Fbox v.val).upper j ≤ growth) →
      ∃ (C : D → StartingColumnCollar)
        (N : ∀ p, NativeOwnerReceiver (deleteAxisPalette P movie) M scale K packetGap receiverDepth fineT mesh outerDepth
          (anchor p.val) (side p.val) (guardBoxes p)),

      let R (p : ↥S) := (N p).box
      let arrivalSide (t : Slot S level len start top) := side (own t).val 2
      let nativePlane (p : ↥S) := (N p).cut

      (∀ t j, j ≠ (2 : Fin 3) → (R (own t)).lower j ≤ (placedGridRoom mesh (coarse t)).lower j ∧
        (placedGridRoom mesh (coarse t)).upper j ≤ (R (own t)).upper j) ∧
      (∀ v j, (R v).upper j - (R v).lower j ≤
        (openCornerReach (f v.val) (L v.val) j : ℤ) + (travel : ℤ) + 2 * (nodeAperture : ℤ) + 2 * mesh) ∧
      (∀ v, (∀ j, if side v.val j then B.lower j + (chartFat : ℤ) ≤ (guardBoxes v).lower j
        else (guardBoxes v).upper j + (chartFat : ℤ) ≤ B.upper j) ∧
        (R v).IsNestedIn B ∧ (∀ j, (R v).lower j < (R v).upper j) ∧
        (∀ j, IsCoarseAtlasCut B 0 mesh chartFat j ((R v).lower j) ∧
          IsCoarseAtlasCut B 0 mesh chartFat j ((R v).upper j)) ∧
        ProjectedRodExterior.NonspanningTwo B (R v)) ∧
      ∀ (W : ∀ z, TwoSidedCohortComb (CohortSize S level len start top z))
        (order : ∀ z, Fin (CohortSize S level len start top z + 1) ≃ ↥(cohortCombMembers S level len start top z))
        (q : Slot S level len start top → Site 3) (array : T → Site 3)
        (hMesh : 0 < mesh)
        (hPairLayout : Pairwise fun z u => Disjoint ((W z).physical mesh hMesh).arena ((W u).physical mesh hMesh).arena),
      (∀ t j, j ≠ (2 : Fin 3) → q t j = coarse t j) →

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
      (∀ z : T, start + (lower : ℤ) ≤ z.val ∧ z.val + (upper : ℤ) ≤ top) →
      chartFat ≤ mesh → (∀ j, (chartFat : ℤ) ≤ B.upper j - B.lower j) →
      StationaryAtlasCuts B 0 mesh chartFat stationaryBoxes →
      (∀ p, (stationaryBoxes p).IsNestedIn B) →
      (∀ p j, (stationaryBoxes p).lower j < (stationaryBoxes p).upper j) →
      (∀ p, ProjectedRodExterior.NonspanningTwo B (stationaryBoxes p)) →
      (Pairwise fun p r => (guardBoxes p).SeparatedBy (guardBoxes r) (max 1 (stationaryGuard : ℤ))) →
      (Pairwise fun p r => (stationaryBoxes p).SeparatedBy (stationaryBoxes r) 1) →
      (∀ p r, (R p).SeparatedBy (B.clippedGuard (stationaryBoxes r) stationaryGuard) 1) →
      (layout.arena ⊆ (⟨fun j => B.lower j + (chartFat : ℤ), fun j => B.upper j - (chartFat : ℤ)⟩ :
          HalfOpenLatticeBox 3).finsetCells) →
      (∀ p, Disjoint layout.arena (paletteHalo (R p) (stationaryGuard + 1)).finsetCells) →
      (∀ p, Disjoint layout.arena (paletteHalo (B.clippedGuard (stationaryBoxes p) stationaryGuard) 1).finsetCells) →
      (∀ t, (mesh : ℤ) ≤ (nativeWideLeadEnds (R (own t)) mesh (q t) (arrivalSide t)).2 -
        (nativeWideLeadEnds (R (own t)) mesh (q t) (arrivalSide t)).1) →
      (∀ t, (tube t).IsNestedIn (guardBoxes (own t))) →
      (∀ t, Disjoint layout.arena (tube t).finsetCells) →
      (∀ t p, Disjoint (tube t).cells (B.clippedGuard (stationaryBoxes p) stationaryGuard).cells) →
      (Pairwise fun t u => Disjoint (tube t).finsetCells (tube u).finsetCells) →
      (Pairwise fun p r => (R p).SeparatedBy (R r) (2 * ((scale * M + packetGap : ℕ) : ℤ))) →
      (receiverDepth : ℤ) ≤ chartFat →
      (∀ z j, (W z).roomSite (PrivateCohortComb.terminal j) = reindexSite cohortRoutingAxes ((order z j).val.elim q array)) →
      minimum ≤ mesh → (M : ℕ) ∣ mesh →
      4 * reserve + (M : ℕ) ≤ chartFat → reserve < chartFat → reserve ≤ collarMargin →
      (projectedOutletWindowWidth period scale KH nativeGap : ℤ) + 2 * (reserve : ℤ) ≤ mesh →
      (∀ t, (max mesh (nativeDepth + 2 * reserve) : ℤ) ≤
        (nativeWideLeadEnds (R (own t)) mesh (q t) (arrivalSide t)).2 -
        (nativeWideLeadEnds (R (own t)) mesh (q t) (arrivalSide t)).1) →
      regularFat + 2 * reserve ≤ mesh → regularClear + 2 * reserve ≤ arrayGap →
      footprintPackingWidth (M : ℕ) scale arrayGap arrayBound ≤ mesh →
      ordinaryCohortShoulderMesh M period radius collarCutoff stationaryGuard maxPorts arrayBound reserve scale KH
        nativeFat regularFat regularClear nativeGap nativeDepth arrayGap ≤ mesh →
      OrdinaryFarRoom B M reserve stationaryGuard mesh S L →
      (∀ p, stationaryActual p ⊆ (stationaryBoxes p).finsetCells) →
      (∀ p, FiniteRegionTiling Q ((stationaryBoxes p).finsetCells \ stationaryActual p)) →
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
        (∀ t p, Disjoint (streams.footprint t).finsetCells (stationaryBoxes p).finsetCells) ∧
        (∀ t p, (streams.footprint t).SeparatedBy (stationaryBoxes p) (stationaryGuard : ℤ)) ∧
        (∀ t, ∀ p ∈ parkedBandPorts S start height level len,
          (streams.footprint t).SeparatedBy (Fbox p) (stationaryGuard : ℤ)) ∧
        (∀ t, ∃ owner : Option T, ∀ z, ∀ p : Fin (X z).count,
          (streams.footprint t).SeparatedBy (arrayFootprint movie ((X z).array p) scale)
            (ordinaryArrayPortGap owner z stationaryGuard mesh arrayGap)) ∧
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
theorem exists_uniformShoulderedJointWallRealizedEvent_sourceCountsFirst_four {P : Finset (Box 4)}
    (hP : TwoAxisCondition P) (movie : Fin 4) : jointWallStatement P movie true := by
  classical
  obtain ⟨Dq, hDq, solve⟩ := exists_uniformShoulderedSelectedWallRealizedEvent_sourceCountsFirst_four hP movie
  obtain ⟨Dn, _, selectNative⟩ := (hP.deleteAxisPalette movie).exists_jointNativeOwnerReceivers_withStartingNear_three
  refine ⟨max Dq Dn, hDq.trans_le (le_max_left _ _), fun M hM hD floor => ?_⟩
  have hMQ : ∀ R ∈ deleteAxisPalette P movie, ∀ j, (R j : ℕ) ∣ (M : ℕ) := by
    intro R hR j
    obtain ⟨V, hV, rfl⟩ := Finset.mem_image.mp hR
    exact hM V hV (movie.succAbove j)
  obtain ⟨nativeMinimum, periodicFat, _, selectNative⟩ := selectNative M hMQ ((le_max_right _ _).trans hD)
  obtain ⟨width, hWide, hFloor, solve⟩ := solve M hM ((le_max_left _ _).trans hD) floor
  refine ⟨width, hWide, hFloor, fun guard hg => ?_⟩
  obtain ⟨qMinimum, hQM, minimum, lower, upper, ordinaryTime, ordinaryTransverse, aperture, radius, collarCutoff, need,
    hMin, hLo, hUp, hOrd, hTransverse, hAperture, hRadius, hTransWidth, hNeed, hNeedEq,
    c, d, period, hCD, hc, hd, hMP, hPeriod, solve⟩ := solve guard hg
  refine ⟨qMinimum, hQM, minimum, lower, upper, ordinaryTime, ordinaryTransverse, aperture, radius, collarCutoff, need,
    hMin, hLo, hUp, hOrd, hTransverse, hAperture, hRadius, hTransWidth, hNeed, hNeedEq, c, d, period, hCD, hc, hd, hMP, hPeriod,
    fun reserve hR hr scaleFloor => ?_⟩
  obtain ⟨scale, hScale, hScaleFloor, hQScale, hPhase, hMPhase,
    KH, nativeFat, nativeClear, hNativeFat, hNativeClear, solve⟩ := solve reserve hR hr (max scaleFloor nativeMinimum)
  obtain ⟨K, receiverAperture, receiverClear, hRAp, hRClear, selectNative⟩ := selectNative scale
    ((le_max_right _ _).trans hScaleFloor) hMPhase
  refine ⟨scale, hScale, (le_max_left _ _).trans hScaleFloor, hQScale, hPhase, hMPhase, KH, nativeFat, nativeClear,
    hNativeFat, hNativeClear, periodicFat, K, receiverAperture, receiverClear, hRAp, hRClear, fun baseFat basePad baseOpening => ?_⟩
  obtain ⟨nativeAperture, pad, fineT, opening, hAp2, hFat, hPad, hApPad, hPadT,
    hPT, hMT, hOpening, hOpenFit, enlarge, solve⟩ := solve K baseFat basePad baseOpening
  refine ⟨nativeAperture, pad, fineT, opening, hAp2, hFat, hPad, hApPad, hPadT, hPT, hMT, hOpening,
    hOpenFit, enlarge, fun maxPorts => ?_⟩
  obtain ⟨arrayBound, regularFat, regularClear, hRegularFat, hRegularClear, sourceBound, solve⟩ := solve maxPorts
  refine ⟨arrayBound, regularFat, regularClear, hRegularFat, hRegularClear, sourceBound, fun stationaryBound => ?_⟩
  obtain ⟨qFat, qClear, hQFat, hQClear, solve⟩ := solve stationaryBound
  refine ⟨qFat, qClear, hQFat, hQClear, ?_⟩
  intro packetGap receiverDepth chartFat nativeGap nativeDepth hgQ hfQ hgRec hdRec hgN hgR hDep
  let bound := sourceBound nativeGap nativeDepth
  have solve := @solve packetGap receiverDepth chartFat nativeGap nativeDepth hgQ hfQ hgN hgR hDep
  intro ι σ κ J _ _ _ ambient I original kind bottomGap topGap length gap countBound maxWidth oldExpansion oldA oldK
    S₀ realized C₀ hC₀ sub hSub hSubPos reverse physicalMinimum physicalClearance hGeom hRawPhysical hGlobal
    held clipIndex clips side L stationaryBoxes stationaryActual clear collarMargin arrayGap stationaryGuard
    S B start height top center len level Fbox f anchor lanes stationary T D A F carrier physical
    hClearanceR hMax hStatCount hStation hClipPair hHistoryDis hHistory hCarrier hCarrierFit hStat hStatClear hPer hMargins
    hHeight hClear hClearStation hPhysicalPos guardBoxes enlargement outerDepth nodeAperture slack landingDepth margin growth coarse banned minSpan turnMargin extra cut
    own dir mesh wing travel required native hNodeAp hNodeFine hNodePad hMinSpan hTurnPos hNodeF hNodeSpan hBend hWindowLocal
    hCoarse hInj hBanned hRequiredMargin hRequiredChart hLandRec hLandMargin hMarginMesh hMarginReach hNear hReachGuard
    hStartMin hStartRoom hStartFoot hSlackCollar hSlackNative hGuardAp hGuardSlack hWingMin hWallFat hTurn hTurnCut hLandBudget
    hLateMargin hPhysicalGrowth hFG hGB hInitialCuts hInitialAway hCopy hGrowth
  have hSize (v : ↥S) (j : Fin 3) : (Fbox v.val).upper j - (Fbox v.val).lower j = (f v.val j : ℤ) := by
    have hi : v.val ∈ I :=
      ((mem_regularPhysicalMovieBandInventory I original movie kind sub v.val).mp v.property).1.1
    have h := ((hGeom v.val hi).nested (movie.succAbove j)).2.1
    exact (Int.toNat_of_nonneg (sub_nonneg.mpr h)).symm
  have hZeroNear (v : ↥S) (j : Fin 3) : openCornerAmbientLo (anchor v.val) (side v.val) (guardBoxes v) j = 0 →
      openCornerAmbientLo (anchor v.val) (side v.val) B j = 0 := by
    intro h
    rcases hNear v j with hh | hh
    · exact hh.2
    · have ht : (0 : ℤ) < nodeAperture := Int.ofNat_lt.mpr (by omega)
      have hm := Int.natCast_nonneg mesh
      change openCornerAmbientLo (anchor v.val) (side v.val) (guardBoxes v) j ≤ -(nodeAperture : ℤ) - mesh at hh
      omega
  obtain ⟨N, C, hRequired, hReach, hGrow, hLand, hReady, hFit, hOrdinary, hStarting, hCEq, hSame, hWidths,
    hNearSel, hOrdFit, hStartFit⟩ :=
    selectNative packetGap receiverDepth hgRec hdRec S level len start top (fun v => Fbox v.val)
      guardBoxes (fun v => f v.val) (fun v => L v.val) (fun v => side v.val) banned fineT pad minSpan turnMargin extra cut
      native coarse enlargement nodeAperture landingDepth outerDepth margin
      (fun j => max stationaryGuard (max periodicFat (need clear j))) slack
      hNodeAp hNodeFine hNodePad hMinSpan hTurnPos hNodeF hSize hNodeSpan hBend hWindowLocal
      hCoarse hInj hBanned hRequiredMargin hLandRec hLandMargin hMarginMesh hMarginReach
      (fun v j => (hNear v j).imp_left And.left) hReachGuard
      (fun i j => ⟨hStartMin i j, (le_max_left _ _).trans (le_max_right _ _)⟩) hStartRoom
  let R (v : ↥S) := (N v).box
  have hRawMargin (v : ↥S) (j : Fin 3) :
      ((Fbox v.val).lower j = B.lower j ∨ growth + (chartFat : ℤ) ≤ (Fbox v.val).lower j - B.lower j) ∧
      ((Fbox v.val).upper j = B.upper j ∨ growth + (chartFat : ℤ) ≤ B.upper j - (Fbox v.val).upper j) := by
    obtain ⟨⟨hp, _⟩, hk⟩ := (mem_regularPhysicalMovieBandInventory I original movie kind sub v.val).mp v.property
    have h := (hGeom v.val hp).boundary_gaps (movie.succAbove j)
    rw [(kind v.val).base_gap_of_not_run hk physicalMinimum physicalClearance j] at h
    exact ⟨h.1.imp_right hPhysicalGrowth.trans, h.2.imp_right hPhysicalGrowth.trans⟩
  have hLatePos : 0 < chartFat := hQFat.trans_le hfQ
  have hAtlas (v : ↥S) :
      (∀ j, if side v.val j then B.lower j + (chartFat : ℤ) ≤ (guardBoxes v).lower j
        else (guardBoxes v).upper j + (chartFat : ℤ) ≤ B.upper j) ∧
      (R v).IsNestedIn B ∧ (∀ j, (R v).lower j < (R v).upper j) ∧
      (∀ j, IsCoarseAtlasCut B 0 mesh chartFat j ((R v).lower j) ∧
        IsCoarseAtlasCut B 0 mesh chartFat j ((R v).upper j)) ∧
      ProjectedRodExterior.NonspanningTwo B (R v) := by
    apply (N v).atlas_from_physical_wallMargins B (Fbox v.val) nodeAperture chartFat growth (by omega) hLatePos
      (hFG v) (hGB v) (hInitialCuts v) (hInitialAway v) (hCopy v) (hGrowth v) (hRawMargin v)
    · intro j hj
      have h := hReach v j
      have hh := hMarginReach v j hj
      have hb := Int.ofNat_le.mpr hLateMargin
      change (openCornerReach (f v.val) (L v.val) j : ℤ) + 1 ≤ (N v).hi j at h
      omega
    · have h : if side v.val 2 then (landingDepth : ℤ) ≤ (N v).cut - (R v).lower 2
          else (landingDepth : ℤ) ≤ (R v).upper 2 - (N v).cut := hLand v
      have hb := Int.ofNat_le.mpr (hLateMargin.trans hLandMargin)
      cases hs : side v.val 2 <;> simp only [hs, Bool.false_eq_true, if_false, if_true] at h ⊢ <;> exact hb.trans h
  refine ⟨C, N, hFit, hGrow, hAtlas, ?_⟩
  let fine (t : Slot S level len start top) := (native t).far
  let arrivalSide (t : Slot S level len start top) := side (own t).val 2
  let plane (t : Slot S level len start top) := (N (own t)).cut
  intro W order q array hMesh hPairLayout hQSame
    localLayout layout remote room path tube lead late lateAt core input arena direct Q
    hCut hMeshFat hAmbient hSCut hStatIn hSP hSNonspan hGuard hSS hRS hArena hRHalo hSHalo
    hLength hTubeIn hLeadApart hLeadStat hLeadPair hSep hDepth hLabels hCoreWide hMeshPer hWidthR hFatR hCollarR
    hWindow hWideLength hRegularMesh hArrayGap hPackWidth hShoulderMesh hFarRoom hActual hInterior
  have hFoot (i : D) (j : Fin 3) : max aperture collarMargin ≤ (C i).footprintWidth j := by
    have h := congrArg (fun C : StartingColumnCollar => C.footprintWidth j) (hCEq i)
    change (C i).footprintWidth j = f (own i.val).val j at h
    exact h.symm ▸ hStartFoot i j
  have hSizeC (i : D) (j : Fin 3) :
      let w := (![ (C i).extensionWidth 0, (C i).collarWidth 0, (C i).collarWidth 1] : Fin 3 → ℕ) j
      max stationaryGuard (need clear j) ≤ w ∧ (M : ℕ) ∣ w ∧
        (C i).footprintWidth j + w + slack ≤ (C i).carrierWidth j := by
    have hf := congrArg (fun C : StartingColumnCollar => C.footprintWidth j) (hCEq i)
    have hl := congrArg (fun C : StartingColumnCollar => C.carrierWidth j) (hCEq i)
    change (C i).footprintWidth j = f (own i.val).val j at hf
    change (C i).carrierWidth j = L (own i.val).val j at hl
    rw [hf, hl]
    have h := hWidths i j
    exact ⟨max_le ((le_max_left _ _).trans h.1)
      ((le_max_right _ _).trans ((le_max_right _ _).trans h.1)), h.2⟩
  have hFitQ (t : Slot S level len start top) (j : Fin 3) (hj : j ≠ 2) :
      (R (own t)).lower j ≤ (placedGridRoom mesh (q t)).lower j ∧
        (placedGridRoom mesh (q t)).upper j ≤ (R (own t)).upper j := by
    simpa only [placedGridRoom, hQSame t j hj] using hFit t j hj
  have hFine (t : Slot S level len start top) (j : Fin 3) (hj : j ≠ 2) :
      fine t j = wideNativeFineLabel enlargement (q t j) := by
    rw [hQSame t j hj]
    exact (hCoarse t j hj).1
  have hTang (t : Slot S level len start top) (j : Fin 3) (hj : j ≠ 2) :
      let land := nativeLandingRoom (R (own t)) fineT wing (fine t) (arrivalSide t) (plane t)
      (R (own t)).lower j ≤ land.lower j ∧ land.upper j ≤ (R (own t)).upper j := by
    intro land
    obtain ⟨hl, hu⟩ := nativeLandingRoom_wideGrid_tangent (R (own t)) fineT enlargement (fine t) (q t)
      (arrivalSide t) (plane t) j hj (hFine t j hj)
    change land.lower j = (placedGridCore mesh (q t)).lower j at hl
    change land.upper j = (placedGridCore mesh (q t)).upper j at hu
    rw [hl, hu]
    have ht := hFitQ t j hj
    have hm := Int.natCast_nonneg mesh
    simp only [placedGridRoom, placedGridCore] at ht ⊢
    omega
  have hWeakLand (v : ↥S) :
      if side v.val 2 then ((max (nativeFat + 2 * reserve) minimum : ℕ) : ℤ) ≤ (N v).cut - (R v).lower 2
      else ((max (nativeFat + 2 * reserve) minimum : ℕ) : ℤ) ≤ (R v).upper 2 - (N v).cut := by
    have h : if side v.val 2 then (landingDepth : ℤ) ≤ (N v).cut - (R v).lower 2
        else (landingDepth : ℤ) ≤ (R v).upper 2 - (N v).cut := hLand v
    have hDepthFine : fineT ≤ landingDepth := (wideNativeGridScale_ge fineT enlargement).trans
      (hMarginMesh.trans hLandMargin)
    have hSmall : ((max (nativeFat + 2 * reserve) minimum : ℕ) : ℤ) ≤ landingDepth :=
      Int.ofNat_le.mpr (hWallFat.trans (hNodeFine.trans hDepthFine))
    cases hs : side v.val 2 <;> simp only [hs, Bool.false_eq_true, if_false, if_true] at h ⊢ <;> omega
  have hStrongLand (t : Slot S level len start top) :
      ((scale * period + nativeGap : ℕ) : ℤ) + 2 * (reserve : ℤ) ≤
        (if arrivalSide t then plane t - (R (own t)).lower 2 else (R (own t)).upper 2 - plane t) := by
    have hh : ((scale * period + nativeGap : ℕ) : ℤ) + 2 * (reserve : ℤ) ≤ (landingDepth : ℤ) := by exact_mod_cast hLandBudget
    have h : if arrivalSide t then (landingDepth : ℤ) ≤ plane t - (R (own t)).lower 2
        else (landingDepth : ℤ) ≤ (R (own t)).upper 2 - plane t := hLand (own t)
    cases hs : arrivalSide t <;> simp only [hs, Bool.false_eq_true, if_false, if_true] at h ⊢ <;> exact hh.trans h
  exact solve ambient I original kind bottomGap topGap length gap countBound maxWidth oldExpansion oldA oldK
    S₀ realized C₀ hC₀ sub hSub hSubPos reverse physicalMinimum physicalClearance hGeom hRawPhysical hGlobal
    held clipIndex clips side L stationaryBoxes stationaryActual clear collarMargin arrayGap stationaryGuard
    hClearanceR hMax hStatCount hStation hClipPair hHistoryDis hHistory hCarrier hCarrierFit hStat hStatClear hPer hMargins
    hHeight hClear hClearStation hPhysicalPos C guardBoxes enlargement W order q array banned minSpan turnMargin extra cut native hMesh hPairLayout
    outerDepth nodeAperture slack N hFoot hSame hSizeC hSlackCollar hSlackNative hGuardAp hGuardSlack hWingMin
    hOrdinary hStarting hOrdFit hStartFit hNearSel hZeroNear (fun v j => by
      have h : (openCornerReach (f v.val) (L v.val) j : ℤ) + 1 ≤ (N v).hi j := hReach v j
      exact (le_add_of_nonneg_right (by decide)).trans h) hCut
    hMeshFat hAmbient (fun v => (hAtlas v).2.2.2.1) hSCut hGB hStatIn (fun v => (hAtlas v).2.2.1) hSP
    (fun v => (hAtlas v).2.2.2.2) hSNonspan hGuard hSS hRS hArena hRHalo hSHalo
    hFitQ hLength hTubeIn hLeadApart hLeadStat hLeadPair hSep hDepth (fun v => (hRequired v).trans_lt hRequiredChart)
    hLabels hCoreWide hMeshPer hWidthR hFatR hCollarR (fun v => (hAtlas v).1) hTurnCut hCEq (hWallFat.trans hNodePad) hTurn
    (fun v j => ⟨hWallFat.trans (hNodeF v j).1, (Nat.add_le_add_left hWallFat _).trans (hNodeF v j).2⟩)
    (fun t => hWallFat.trans (hNodeSpan t))
    (by
      intro v x hx
      have h := (hReady v).1 x hx
      change if side v.val 2 then (N v).cut + 1 ≤ x 2 else x 2 + 1 < (N v).cut at h
      change if side v.val 2 then (N v).cut ≤ x 2 else x 2 < (N v).cut
      cases hs : side v.val 2 <;> simp only [hs, Bool.false_eq_true, if_false, if_true] at h ⊢ <;> omega)
    (fun v t => (hReady v).2.2 t)
    (by
      intro v t
      exact (Int.ofNat_le.mpr (hWallFat.trans hNodeFine)).trans ((hReady v).2.1 t))
    hWeakLand hFine hTang hStrongLand hWindow hWideLength hRegularMesh hArrayGap hPackWidth hShoulderMesh hFarRoom hActual hInterior

/-- The same event certificate with the original parameter order. -/
theorem exists_uniformShoulderedJointWallRealizedEvent_four {P : Finset (Box 4)}
    (hP : TwoAxisCondition P) (movie : Fin 4) : jointWallStatement P movie false := by
  classical
  obtain ⟨Dq, hDq, solve⟩ := exists_uniformShoulderedJointWallRealizedEvent_sourceCountsFirst_four hP movie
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
    KH, nativeFat, nativeClear, hNativeFat, hNativeClear, periodicFat, K, receiverAperture, receiverClear,
    hRAp, hRClear, solve⟩ := solve reserve hR hr scaleFloor
  refine ⟨scale, hScale, hScaleFloor, hQScale, hPhase, hMPhase, KH, nativeFat, nativeClear,
    hNativeFat, hNativeClear, periodicFat, K, receiverAperture, receiverClear, hRAp, hRClear,
    fun baseFat basePad baseOpening => ?_⟩
  obtain ⟨nativeAperture, pad, fineT, opening, hAp2, hFat, hPad, hApPad, hPadT,
    hPT, hMT, hOpening, hOpenFit, enlarge, solve⟩ := solve baseFat basePad baseOpening
  refine ⟨nativeAperture, pad, fineT, opening, hAp2, hFat, hPad, hApPad, hPadT, hPT, hMT, hOpening,
    hOpenFit, enlarge, fun maxPorts => ?_⟩
  exact WallEventSourceOrder.to_legacy (by intro _ _ _ _ applyRule cert hGap hDepth; exact applyRule (cert hGap hDepth)) (solve maxPorts)

end ContinuousRectangleTilings.LiteralCohortTags
