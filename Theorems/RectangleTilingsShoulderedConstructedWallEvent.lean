import Theorems.RectangleTilingsShoulderedJointSelectedWallEvent
import Theorems.RectangleTilingsConstructedRegularEventAtlas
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

private abbrev constructedWallStatement (P : Finset (Box 4)) (movie : Fin 4) (sourceFirst : Bool) : Prop :=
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
      ∀ (long : σ → Fin 3)
        (minimumLead rawWidth stationaryWidth roomMargin : ℕ)
        (compartment : T → HalfOpenLatticeBox 3) (hMesh : 0 < mesh),
      let rawHalo (v : ↥S) := paletteHalo (R v) (stationaryGuard + 1)
      let statHalo (p : σ) := paletteHalo (B.clippedGuard (stationaryBoxes p) stationaryGuard) 1
      let nSlots := Fintype.card (Slot S level len start top)
      let nCuts := Fintype.card (Cut S level len start top)
      let size := max rawWidth stationaryWidth
      let nObs := Fintype.card ↥S + Fintype.card σ
      let deck := nCuts + nObs * size + nSlots * rawWidth + (nSlots + nCuts)
      let spine := 1 + nObs * size + (nSlots + nCuts)
      let combReserve (j : Fin 3) := if j = 0 then deck else if j = 2 then spine else 0
      let inset := (chartFat : ℤ) + gridPitch mesh
      (∀ v j, (rawHalo v).upper j - (rawHalo v).lower j ≤ (rawWidth : ℤ)) →
      (∀ p j, j ≠ long p → (statHalo p).upper j - (statHalo p).lower j ≤ (stationaryWidth : ℤ)) →
      (∀ t j, j ≠ (2 : Fin 3) →
        coarse t j ∉ stationaryLeadBans (Finset.univ : Finset σ) statHalo long mesh j) →
      minimumLead + (Fintype.card ↥S * rawWidth + Fintype.card σ * stationaryWidth + nSlots + 1) *
        (4 * mesh) + 3 * mesh ≤ outerDepth →
      max mesh (nativeDepth + 2 * reserve) ≤ minimumLead → inset ≤ (minimumLead : ℤ) →
      (∀ t, if arrivalSide t then B.lower 2 + inset ≤ (guardBoxes (own t)).lower 2
        else (guardBoxes (own t)).upper 2 + inset ≤ B.upper 2) →
      (∀ t j, j ≠ (2 : Fin 3) → B.lower j + inset ≤ (placedGridRoom mesh (coarse t)).lower j ∧
        (placedGridRoom mesh (coarse t)).upper j + inset ≤ B.upper j) →
      (∀ j, 2 * (chartFat : ℤ) + ((combReserve j : ℤ) + 2) * gridPitch mesh ≤ B.upper j - B.lower j) →
      (∀ z j, B.lower j + inset ≤ (compartment z).lower j ∧ (compartment z).upper j + inset ≤ B.upper j) →
      (∀ z j, 2 * (roomMargin : ℤ) + ((nCuts : ℤ) + (nObs * size + nSlots : ℕ) + 3) * gridPitch mesh ≤
        (compartment z).upper j - (compartment z).lower j) →
      (∀ z : T, start + (lower : ℤ) ≤ z.val ∧ z.val + (upper : ℤ) ≤ top) →
      chartFat ≤ mesh → (∀ j, (chartFat : ℤ) ≤ B.upper j - B.lower j) →
      StationaryAtlasCuts B 0 mesh chartFat stationaryBoxes →
      (∀ p, (stationaryBoxes p).IsNestedIn B) →
      (∀ p j, (stationaryBoxes p).lower j < (stationaryBoxes p).upper j) →
      (∀ p, ProjectedRodExterior.NonspanningTwo B (stationaryBoxes p)) →
      (Pairwise fun p r => (guardBoxes p).SeparatedBy (guardBoxes r) (max 1 (stationaryGuard : ℤ))) →
      (Pairwise fun p r => (stationaryBoxes p).SeparatedBy (stationaryBoxes r) 1) →
      (∀ p r, (R p).SeparatedBy (B.clippedGuard (stationaryBoxes r) stationaryGuard) 1) →
      (Pairwise fun p r => (R p).SeparatedBy (R r) (2 * ((scale * M + packetGap : ℕ) : ℤ))) →
      (receiverDepth : ℤ) ≤ chartFat →
      minimum ≤ mesh → (M : ℕ) ∣ mesh →
      4 * reserve + (M : ℕ) ≤ chartFat → reserve < chartFat → reserve ≤ collarMargin →
      (projectedOutletWindowWidth period scale KH nativeGap : ℤ) + 2 * (reserve : ℤ) ≤ mesh →
      regularFat + 2 * reserve ≤ mesh → regularClear + 2 * reserve ≤ arrayGap →
      footprintPackingWidth (M : ℕ) scale arrayGap arrayBound ≤ mesh →
      ordinaryCohortShoulderMesh M period radius collarCutoff stationaryGuard maxPorts arrayBound reserve scale KH
        nativeFat regularFat regularClear nativeGap nativeDepth arrayGap ≤ mesh →
      OrdinaryFarRoom B M reserve stationaryGuard mesh S L →
      (∀ p, stationaryActual p ⊆ (stationaryBoxes p).finsetCells) →
      (∀ p, FiniteRegionTiling (deleteAxisPalette P movie) ((stationaryBoxes p).finsetCells \ stationaryActual p)) →
      ∃ (q : Slot S level len start top → Site 3) (array : T → Site 3)
        (W : ∀ z, TwoSidedCohortComb (CohortSize S level len start top z))
        (order : ∀ z, Fin (CohortSize S level len start top z + 1) ≃
          ↥(cohortCombMembers S level len start top z))
        (hPairLayout : Pairwise fun z u => Disjoint ((W z).physical mesh hMesh).arena ((W u).physical mesh hMesh).arena),
      (∀ t j, j ≠ (2 : Fin 3) → q t j = coarse t j) ∧
      (∀ z j, (W z).roomSite (PrivateCohortComb.terminal j) = reindexSite cohortRoutingAxes ((order z j).val.elim q array)) ∧
      (∀ z j, (compartment z).lower j + (roomMargin : ℤ) ≤ (placedGridRoom mesh (array z)).lower j ∧
        (placedGridRoom mesh (array z)).upper j + (roomMargin : ℤ) ≤ (compartment z).upper j) ∧

      let localLayout := twoSidedCohortLayout S level len start top W order arrivalSide mesh hMesh
      let layout := commonTwoSidedCohortLayout S level len start top W order arrivalSide mesh hMesh hPairLayout
      let _remote := cohortNativeRoom S level len start top order
      let room (z : T) := (localLayout z).roomCore (localCohortOutputRoom order z)
      let path (t : Slot S level len start top) := (native t).nativePathCore (R (own t)) wing (nativePlane (own t))
      let lead (t : Slot S level len start top) := nativeWideLeadTube (R (own t)) mesh (q t) (arrivalSide t) true
      let _late := layout.innerNetwork ∪ Finset.univ.biUnion (fun t => (lead t).finsetCells)
      let lateAt (z : T) := (localLayout z).innerNetwork ∪
        Finset.univ.biUnion (fun t : CohortNative z => (lead t.val).finsetCells)
      let core (z : T) := (Finset.univ.biUnion fun t : CohortNative z => path t.val) ∪ lateAt z
      let input (z : T) := (groups S level len start top z).biUnion
        (slotTrimmedInput S level len start top F carrier C)
      let arena (z : T) := input z ∪ core z
      let direct (t : D) := (C t).directBase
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
theorem exists_uniformShoulderedConstructedWallRealizedEvent_sourceCountsFirst_four {P : Finset (Box 4)}
    (hP : TwoAxisCondition P) (movie : Fin 4) : constructedWallStatement P movie true := by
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
  obtain ⟨scale, hScale, hScaleFloor, hQScale, hPhase, hMPhase, KH, nativeFat, nativeClear, hNativeFat, hNativeClear,
    periodicFat, K, receiverAperture, receiverClear, hRAp, hRClear, solve⟩ := solve reserve hR hr scaleFloor
  refine ⟨scale, hScale, hScaleFloor, hQScale, hPhase, hMPhase, KH, nativeFat, nativeClear,
    hNativeFat, hNativeClear, periodicFat, K, receiverAperture, receiverClear, hRAp, hRClear, fun baseFat basePad baseOpening => ?_⟩
  obtain ⟨nativeAperture, pad, fineT, opening, hAp2, hFat, hPad, hApPad, hPadT,
    hPT, hMT, hOpening, hOpenFit, enlarge, solve⟩ := solve baseFat basePad baseOpening
  refine ⟨nativeAperture, pad, fineT, opening, hAp2, hFat, hPad, hApPad, hPadT, hPT, hMT, hOpening,
    hOpenFit, enlarge, fun maxPorts => ?_⟩
  obtain ⟨arrayBound, regularFat, regularClear, hRegularFat, hRegularClear, sourceBound, solve⟩ := solve maxPorts
  refine ⟨arrayBound, regularFat, regularClear, hRegularFat, hRegularClear, sourceBound, fun stationaryBound => ?_⟩
  obtain ⟨qFat, qClear, hQFat, hQClear, solve⟩ := solve stationaryBound
  refine ⟨qFat, qClear, hQFat, hQClear, ?_⟩
  intro packetGap receiverDepth chartFat nativeGap nativeDepth hgQ hfQ hgRec hdRec hgN hgR hDep
  let bound := sourceBound nativeGap nativeDepth
  have solve := @solve packetGap receiverDepth chartFat nativeGap nativeDepth hgQ hfQ hgRec hdRec hgN hgR hDep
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
  obtain ⟨C, N, hFit, hGrow, hAtlas, stage⟩ :=
    solve ambient I original kind bottomGap topGap length gap countBound maxWidth oldExpansion oldA oldK
      S₀ realized C₀ hC₀ sub hSub hSubPos reverse physicalMinimum physicalClearance hGeom hRawPhysical hGlobal
      held clipIndex clips side L stationaryBoxes stationaryActual clear collarMargin arrayGap stationaryGuard
      hClearanceR hMax hStatCount hStation hClipPair hHistoryDis hHistory hCarrier hCarrierFit hStat hStatClear hPer hMargins
      hHeight hClear hClearStation hPhysicalPos guardBoxes enlargement outerDepth nodeAperture slack landingDepth margin growth coarse banned minSpan turnMargin extra cut
      native hNodeAp hNodeFine hNodePad hMinSpan hTurnPos hNodeF hNodeSpan hBend hWindowLocal
      hCoarse hInj hBanned hRequiredMargin hRequiredChart hLandRec hLandMargin hMarginMesh hMarginReach hNear hReachGuard
      hStartMin hStartRoom hStartFoot hSlackCollar hSlackNative hGuardAp hGuardSlack hWingMin hWallFat hTurn hTurnCut hLandBudget
      hLateMargin hPhysicalGrowth hFG hGB hInitialCuts hInitialAway hCopy hGrowth
  refine ⟨C, N, hFit, hGrow, hAtlas, ?_⟩
  let R (v : ↥S) := (N v).box
  let arrivalSide (t : Slot S level len start top) := side (own t).val 2
  intro long minimumLead rawWidth stationaryWidth roomMargin compartment hMesh rawHalo statHalo nSlots nCuts size nObs deck spine
    combReserve inset hRawWidth hStatWidth hBans hRay hLeadMin hMinInset hNormalInset hOldInset hAmbientWidth hComp hCompWidth
    hCut hMeshFat hAmbient hSCut hStatIn hSP hSNonspan hGuard hSS hRS hSep hDepth hCoreWide hMeshPer
    hWidthR hFatR hCollarR hWindow hRegularMesh hArrayGap hPackWidth hShoulderMesh hFarRoom hActual hInterior
  obtain ⟨q, array, W, order, hPairLayout, hQSame, hLabels, hArrayFit, hArena, hRHalo, hSHalo,
    hTubeIn, hLength, hLeadApart, hLeadStat, hLeadPair⟩ :=
    exists_constructedRegularEventAtlas S level len start top B R guardBoxes
      (fun p => B.clippedGuard (stationaryBoxes p) stationaryGuard) long mesh chartFat minimumLead rawWidth
      stationaryGuard stationaryWidth outerDepth roomMargin hMesh coarse arrivalSide compartment
      (fun v => (N v).nested) hGB hRawWidth hStatWidth hFit hBans (hInj 1 (by decide)) hRay
      (fun t => (N (own t)).far_nested) hMinInset hNormalInset hOldInset hAmbientWidth hComp hCompWidth
  have hWideLength (t : Slot S level len start top) :
      (max mesh (nativeDepth + 2 * reserve) : ℤ) ≤
      (nativeWideLeadEnds (R (own t)) mesh (q t) (arrivalSide t)).2 -
        (nativeWideLeadEnds (R (own t)) mesh (q t) (arrivalSide t)).1 :=
    (by exact_mod_cast hLeadMin : (max mesh (nativeDepth + 2 * reserve) : ℤ) ≤ (minimumLead : ℤ)).trans (hLength t)
  have hLength' (t : Slot S level len start top) :
      (mesh : ℤ) ≤ (nativeWideLeadEnds (R (own t)) mesh (q t) (arrivalSide t)).2 -
        (nativeWideLeadEnds (R (own t)) mesh (q t) (arrivalSide t)).1 :=
    (le_max_left _ _).trans (hWideLength t)
  exact ⟨q, array, W, order, hPairLayout, hQSame, hLabels, hArrayFit,
    stage W order q array hMesh hPairLayout hQSame hCut hMeshFat hAmbient hSCut hStatIn hSP hSNonspan hGuard hSS hRS
      hArena hRHalo hSHalo hLength' hTubeIn hLeadApart hLeadStat hLeadPair hSep hDepth hLabels hCoreWide hMeshPer
      hWidthR hFatR hCollarR hWindow hWideLength hRegularMesh hArrayGap hPackWidth hShoulderMesh hFarRoom hActual hInterior⟩

/-- The same event certificate with the original parameter order. -/
theorem exists_uniformShoulderedConstructedWallRealizedEvent_four {P : Finset (Box 4)}
    (hP : TwoAxisCondition P) (movie : Fin 4) : constructedWallStatement P movie false := by
  classical
  obtain ⟨Dq, hDq, solve⟩ := exists_uniformShoulderedConstructedWallRealizedEvent_sourceCountsFirst_four hP movie
  refine ⟨Dq, hDq, fun M hM hDM floor => ?_⟩
  obtain ⟨width, hWide, hFloor, solve⟩ := solve M hM hDM floor
  refine ⟨width, hWide, hFloor, fun guard hg => ?_⟩
  obtain ⟨qMinimum, hQM, minimum, lower, upper, ordinaryTime, ordinaryTransverse, aperture, radius, collarCutoff, need,
    hMin, hLo, hUp, hOrd, hTransverse, hAperture, hRadius, hTransWidth, hNeed, hNeedEq,
    c, d, period, hCD, hc, hd, hMP, hPeriod, solve⟩ := solve guard hg
  refine ⟨qMinimum, hQM, minimum, lower, upper, ordinaryTime, ordinaryTransverse, aperture, radius, collarCutoff, need,
    hMin, hLo, hUp, hOrd, hTransverse, hAperture, hRadius, hTransWidth, hNeed, hNeedEq, c, d, period, hCD, hc, hd, hMP, hPeriod,
    fun reserve hR hr scaleFloor => ?_⟩
  obtain ⟨scale, hScale, hScaleFloor, hQScale, hPhase, hMPhase, KH, nativeFat, nativeClear, hNativeFat, hNativeClear,
    periodicFat, K, receiverAperture, receiverClear, hRAp, hRClear, solve⟩ := solve reserve hR hr scaleFloor
  refine ⟨scale, hScale, hScaleFloor, hQScale, hPhase, hMPhase, KH, nativeFat, nativeClear,
    hNativeFat, hNativeClear, periodicFat, K, receiverAperture, receiverClear, hRAp, hRClear, fun baseFat basePad baseOpening => ?_⟩
  obtain ⟨nativeAperture, pad, fineT, opening, hAp2, hFat, hPad, hApPad, hPadT,
    hPT, hMT, hOpening, hOpenFit, enlarge, solve⟩ := solve baseFat basePad baseOpening
  refine ⟨nativeAperture, pad, fineT, opening, hAp2, hFat, hPad, hApPad, hPadT, hPT, hMT, hOpening,
    hOpenFit, enlarge, fun maxPorts => ?_⟩
  exact WallEventSourceOrder.to_legacy (by intro _ _ _ _ applyRule cert hGap hDepth; exact applyRule (cert hGap hDepth)) (solve maxPorts)

end ContinuousRectangleTilings.LiteralCohortTags
