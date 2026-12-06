import Theorems.RectangleTilingsShoulderedOrientedPreparedWallEvent
import Theorems.RectangleTilingsEventStationaryGuardBox
import Theorems.RectangleTilingsOrdinaryNativePhysicalClearance
import Theorems.RectangleTilingsOrdinaryArrayRoomClearance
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

def ordinaryArrayPortGap {κ : Type} (owner : Option κ) (z : κ)
    (requested mesh arrayGap : ℕ) : ℤ := by
  classical
  exact if owner = some z then (requested : ℤ) else (mesh : ℤ) + (arrayGap : ℤ)

theorem le_ordinaryArrayPortGap {κ : Type} (owner : Option κ) (z : κ)
    {requested mesh arrayGap : ℕ} (hGap : requested ≤ mesh + arrayGap) :
    (requested : ℤ) ≤ ordinaryArrayPortGap owner z requested mesh arrayGap := by
  classical
  unfold ordinaryArrayPortGap
  split
  · exact le_rfl
  · exact_mod_cast hGap

private abbrev selectedWallStatement (P : Finset (Box 4)) (movie : Fin 4) (sourceFirst : Bool) : Prop :=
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
      ∀ (C : D → StartingColumnCollar)
        (guardBoxes : ↥S → HalfOpenLatticeBox 3)
        (enlargement : ℕ)
        (W : ∀ z, TwoSidedCohortComb (CohortSize S level len start top z))
        (order : ∀ z, Fin (CohortSize S level len start top z + 1) ≃
          ↥(cohortCombMembers S level len start top z))
        (q : Slot S level len start top → Site 3) (array : T → Site 3)
        (banned : Fin 3 → Finset ℤ) (minSpan turnMargin extra : ℕ)
        (cut : Slot S level len start top → ℤ),
      let own := eventOwner S level len start top
      let dir := LiteralCohortTags.axis S level len start top
      ∀ (native : ∀ t : Slot S level len start top,
        FixedApertureBentExit J banned fineT pad minSpan turnMargin extra
          (Fbox (own t).val) (f (own t).val) (L (own t).val) (side (own t).val) (dir t) (cut t)),
      let mesh := wideNativeGridScale fineT enlargement
      let wing := wideNativeGridWing fineT enlargement
      ∀ (hMesh : 0 < mesh)
        (hPairLayout : Pairwise fun z u => Disjoint ((W z).physical mesh hMesh).arena ((W u).physical mesh hMesh).arena)
        (outerDepth nativeGuardAperture slack : ℕ)
        (N : ∀ p, NativeOwnerReceiver (deleteAxisPalette P movie) M scale K packetGap receiverDepth fineT mesh outerDepth
          (anchor p.val) (side p.val) (guardBoxes p)),
      let R (p : ↥S) := (N p).box
      let omitted (p : ↥S) := (N p).omitted
      let receive (p : ↥S) := (N p).site
      let fine (t : Slot S level len start top) := (native t).far
      let arrivalSide (t : Slot S level len start top) := side (own t).val 2
      let nativePlane (p : ↥S) := (N p).cut
      let plane (t : Slot S level len start top) := nativePlane (own t)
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
      let mode := eventMode S level len start top
      let terminal (v : ↥S) := (mode v.val).nativeTerminals (anchor v.val) (side v.val) (f v.val) (L v.val)
      let slots (v : ↥S) := ↥(nativeNodeSlots S level len start top v)
      let occupied (d : D) := (C d).original.footprint.finsetCells ∪ (C d).directBase ∪ (C d).remainingG
      (∀ t j, max aperture collarMargin ≤ (C t).footprintWidth j) →
      (∀ t, (C t).extensionWidth 0 = (C t).extensionWidth 1) →
      (∀ t j, let w := (![ (C t).extensionWidth 0, (C t).collarWidth 0, (C t).collarWidth 1] : Fin 3 → ℕ) j
        max stationaryGuard (need clear j) ≤ w ∧ (M : ℕ) ∣ w ∧
          (C t).footprintWidth j + w + slack ≤ (C t).carrierWidth j) →
      collarMargin ≤ slack → nativeFat + 2 * reserve ≤ slack →
      guard ≤ (nativeGuardAperture : ℤ) → guard ≤ (slack : ℤ) → wing ≤ minSpan →
      (∀ v, mode v.val ≠ .startingParked → omitted v = terminal v ∪ (nativeNodeSlots S level len start top v).biUnion path) →
      (∀ d : D, omitted (own d.val) = occupied d ∪ path d.val) →
      (∀ v, mode v.val ≠ .startingParked →
        (∀ t : slots v, path t.val ⊆ (R v).finsetCells ∧ Disjoint (terminal v) (path t.val)) ∧
        (Pairwise fun t u : slots v => Disjoint (path t.val) (path u.val)) ∧ terminal v ⊆ (R v).finsetCells) →
      (∀ d : D, wing ≤ (native d.val).native.span →
        omitted (own d.val) ⊆ (R (own d.val)).finsetCells ∧ Disjoint (occupied d) (path d.val)) →
      (∀ d : D, ∀ j, let v := own d.val
        ((N v).lo j = 0 ∧ openCornerAmbientLo (anchor v.val) (side v.val) (guardBoxes v) j = 0) ∨
          (N v).lo j + (nativeGuardAperture : ℤ) ≤ 0) →
      (∀ v j, openCornerAmbientLo (anchor v.val) (side v.val) (guardBoxes v) j = 0 →
        openCornerAmbientLo (anchor v.val) (side v.val) B j = 0) →
      (∀ v j, (openCornerReach (f v.val) (L v.val) j : ℤ) ≤ (N v).hi j) →
      (∀ z : T, start + (lower : ℤ) ≤ z.val ∧ z.val + (upper : ℤ) ≤ top) →
      chartFat ≤ mesh → (∀ j, (chartFat : ℤ) ≤ B.upper j - B.lower j) →
      (∀ p j, IsCoarseAtlasCut B 0 mesh chartFat j ((R p).lower j) ∧
        IsCoarseAtlasCut B 0 mesh chartFat j ((R p).upper j)) →
      StationaryAtlasCuts B 0 mesh chartFat stationaryBoxes →
      (∀ p, (guardBoxes p).IsNestedIn B) →
      (∀ p, (stationaryBoxes p).IsNestedIn B) →
      (∀ p j, (R p).lower j < (R p).upper j) →
      (∀ p j, (stationaryBoxes p).lower j < (stationaryBoxes p).upper j) →
      (∀ p, ProjectedRodExterior.NonspanningTwo B (R p)) →
      (∀ p, ProjectedRodExterior.NonspanningTwo B (stationaryBoxes p)) →
      (Pairwise fun p r => (guardBoxes p).SeparatedBy (guardBoxes r) (max 1 (stationaryGuard : ℤ))) →
      (Pairwise fun p r => (stationaryBoxes p).SeparatedBy (stationaryBoxes r) 1) →
      (∀ p r, (R p).SeparatedBy (B.clippedGuard (stationaryBoxes r) stationaryGuard) 1) →
      (layout.arena ⊆ (⟨fun j => B.lower j + (chartFat : ℤ), fun j => B.upper j - (chartFat : ℤ)⟩ :
          HalfOpenLatticeBox 3).finsetCells) →
      (∀ p, Disjoint layout.arena (paletteHalo (R p) (stationaryGuard + 1)).finsetCells) →
      (∀ p, Disjoint layout.arena (paletteHalo (B.clippedGuard (stationaryBoxes p) stationaryGuard) 1).finsetCells) →
      (∀ t j, j ≠ (2 : Fin 3) → (R (own t)).lower j ≤ (placedGridRoom mesh (q t)).lower j ∧
        (placedGridRoom mesh (q t)).upper j ≤ (R (own t)).upper j) →
      (∀ t, (mesh : ℤ) ≤ (nativeWideLeadEnds (R (own t)) mesh (q t) (arrivalSide t)).2 -
        (nativeWideLeadEnds (R (own t)) mesh (q t) (arrivalSide t)).1) →
      (∀ t, (tube t).IsNestedIn (guardBoxes (own t))) →
      (∀ t, Disjoint layout.arena (tube t).finsetCells) →
      (∀ t p, Disjoint (tube t).cells (B.clippedGuard (stationaryBoxes p) stationaryGuard).cells) →
      (Pairwise fun t u => Disjoint (tube t).finsetCells (tube u).finsetCells) →
      (Pairwise fun p r => (R p).SeparatedBy (R r) (2 * ((scale * M + packetGap : ℕ) : ℤ))) →
      (receiverDepth : ℤ) ≤ chartFat → (∀ p, (receive p).required < chartFat) →
      (∀ z j, (W z).roomSite (PrivateCohortComb.terminal j) = reindexSite cohortRoutingAxes ((order z j).val.elim q array)) →
      minimum ≤ mesh → (M : ℕ) ∣ mesh →
      4 * reserve + (M : ℕ) ≤ chartFat → reserve < chartFat → reserve ≤ collarMargin →
      (∀ p j, if side p.val j then B.lower j + (chartFat : ℤ) ≤ (guardBoxes p).lower j
        else (guardBoxes p).upper j + (chartFat : ℤ) ≤ B.upper j) →
      (∀ t, (reserve : ℤ) < cut t) →
      (∀ i, let v := own i.val
        C i = ⟨anchor v.val, side v.val, f v.val, L v.val, (C i).collarWidth, (C i).extensionWidth⟩) →
      max (nativeFat + 2 * reserve) minimum ≤ pad → max (nativeFat + 2 * reserve) minimum ≤ turnMargin →
      (∀ v : ↥S, ∀ j, max (nativeFat + 2 * reserve) minimum ≤ f v.val j ∧ f v.val j + max (nativeFat + 2 * reserve) minimum ≤ L v.val j) →
      (∀ t, max (nativeFat + 2 * reserve) minimum ≤ (native t).native.span) →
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
      (∀ t j, j ≠ (2 : Fin 3) → fine t j = wideNativeFineLabel enlargement (q t j)) →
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
theorem exists_uniformShoulderedSelectedWallRealizedEvent_sourceCountsFirst_four {P : Finset (Box 4)}
    (hP : TwoAxisCondition P) (movie : Fin 4) : selectedWallStatement P movie true := by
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
    S B start height top center len level Fbox f anchor lanes stationary T D A F carrier physical
    hClearanceR hMax hStatCount hStation hClipPair hHistoryDis hHistory hCarrier hCarrierFit hStat hStatClear hPer hMargins
    hHeight hClear hClearStation hPhysicalPos C guardBoxes enlargement W order q array banned minSpan turnMargin extra cut own dir native mesh wing
    hMesh hPairLayout outerDepth nativeGuardAperture slack N R omitted receive fine arrivalSide nativePlane plane
    localLayout layout remote room path tube lead late lateAt core input arena direct Q
    mode terminal slots occupied hFoot hSame hWidths hSlackCollar hSlackNative hGuardAp hGuardSlack hWingMin
    hOrdinary hStarting hOrdFit hStartFit hNearSel hGuardWall hReach hCut
    hMeshFat hAmbient hRCut hSCut hGB hStatIn hRP hSP hRNonspan hSNonspan hGuard hSS hRS hArena hRHalo hSHalo
    hFit hLength hTubeIn hLeadApart hLeadStat hLeadPair hSep hDepth hRequired hLabels hCoreWide hMeshPer
    hWidthR hFatR hCollarR hGuardReserve hTurnCut hCEq hWidthPad hTurn hSourceWidths hSpan Jv Y old before
    hOld hBaseline hColDepth hLandDepth hFine hTang hNativeDepth hWindow hWideLength hRegularMesh
    hArrayGap hPackWidth hShoulderMesh hFarRoom hActual hInterior
  have hRG (v : ↥S) : (R v).IsNestedIn (guardBoxes v) := (N v).nested
  have hRB (v : ↥S) : (R v).IsNestedIn B := fun j => by
    have h₁ := hRG v j
    have h₂ := hGB v j
    exact ⟨h₂.1.trans h₁.1, h₁.2.1, h₁.2.2.trans h₂.2.2⟩
  have hTermNest (v : ↥S) (k : Fin 3) : ((A v.val).terminalBoxes k).IsNestedIn (R v) :=
    (N v).terminalBoxes_nested_of_reach (f v.val) (L v.val) (fun j => (hPer v.val v.property j).1)
      (hReach v) k
  have hDirectFit (d : D) : (C d).original.carrier.IsNestedIn B ∧ (C d).extensionWidth 0 = (C d).extensionWidth 1 := by
    let v := own d.val
    have hs := congrArg StartingColumnCollar.original (hCEq d)
    change (C d).original = A v.val at hs
    refine ⟨?_, hSame d⟩
    rw [hs]
    have hn := openCornerCarrier_nested_nativeNode (anchor v.val) (side v.val) (f v.val) (L v.val)
      (N v).lo (N v).hi (fun j => (hPer v.val v.property j).1) (N v).lo_nonpos (hReach v)
    exact fun j => ⟨(hRB v j).1.trans (hn j).1, (hn j).2.1, (hn j).2.2.trans (hRB v j).2.2⟩
  have hSizes (d : D) (j : Fin 3) :
      let w := (![ (C d).extensionWidth 0, (C d).collarWidth 0, (C d).collarWidth 1] : Fin 3 → ℕ) j
      need clear j ≤ w ∧ (M : ℕ) ∣ w ∧ (C d).footprintWidth j + w + collarMargin ≤ (C d).carrierWidth j := by
    have h := hWidths d j
    exact ⟨(le_max_right _ _).trans h.1, h.2.1, (Nat.add_le_add_left hSlackCollar _).trans h.2.2⟩
  have hWidthLate (d : D) (j : Fin 3) :
      f (own d.val).val j + (![ (C d).extensionWidth 0, (C d).collarWidth 0, (C d).collarWidth 1] : Fin 3 → ℕ) j +
        slack ≤ L (own d.val).val j := by
    have h := (hWidths d j).2.2
    have hF := congrArg (fun C : StartingColumnCollar => C.footprintWidth j) (hCEq d)
    have hL := congrArg (fun C : StartingColumnCollar => C.carrierWidth j) (hCEq d)
    change (C d).footprintWidth j = f (own d.val).val j at hF
    change (C d).carrierWidth j = L (own d.val).val j at hL
    rw [hF, hL] at h
    exact h
  have hY (d : D) : (C d).footprintWidth 1 + (C d).collarWidth 0 ≤ (C d).carrierWidth 1 := by
    have h := (hWidths d 1).2.2
    exact (Nat.le_add_right _ _).trans h
  have hZ (d : D) : (C d).footprintWidth 2 + (C d).collarWidth 1 ≤ (C d).carrierWidth 2 := by
    have h := (hWidths d 2).2.2
    exact (Nat.le_add_right _ _).trans h
  have hSourceY (d : D) : f (own d.val).val 1 + (C d).collarWidth 0 + (nativeFat + 2 * reserve) ≤ L (own d.val).val 1 :=
    (Nat.add_le_add_left hSlackNative _).trans (hWidthLate d 1)
  have hSourceZ (d : D) : f (own d.val).val 2 + (C d).collarWidth 1 + (nativeFat + 2 * reserve) ≤ L (own d.val).val 2 :=
    (Nat.add_le_add_left hSlackNative _).trans (hWidthLate d 2)
  have hPlainArena : layout.arena ⊆ B.finsetCells := by
    intro x hx
    have hh := (HalfOpenLatticeBox.mem_finsetCells_iff _ x).mp (hArena hx)
    exact (B.mem_finsetCells_iff x).mpr fun j =>
      ⟨(le_add_of_nonneg_right (Int.natCast_nonneg chartFat)).trans (hh j).1,
        (hh j).2.trans_le (sub_le_self _ (Int.natCast_nonneg chartFat))⟩
  have hGuard' : Pairwise fun v w => (guardBoxes v).SeparatedBy (guardBoxes w) 1 :=
    fun _ _ h => HalfOpenLatticeBox.SeparatedBy.lower_gap (hGuard h) (le_max_left _ _)
  have hRHalo' (v : ↥S) : Disjoint layout.arena (paletteHalo (R v) 1).finsetCells := by
    apply (hRHalo v).mono_right
    intro x hx
    apply ((paletteHalo (R v) (stationaryGuard + 1)).mem_finsetCells_iff x).mpr
    intro j
    have hj := ((paletteHalo (R v) 1).mem_finsetCells_iff x).mp hx j
    simp only [paletteHalo, Nat.cast_add, Nat.cast_one] at hj ⊢
    have hn := Int.natCast_nonneg stationaryGuard
    exact ⟨by omega, by omega⟩
  let foreign (p : σ) := B.clippedGuard (stationaryBoxes p) stationaryGuard
  have hForeignNested (p : σ) : (stationaryBoxes p).IsNestedIn (foreign p) :=
    (B.clippedGuard_nested (stationaryBoxes p) stationaryGuard (hStatIn p)).1
  have hRS' (v : ↥S) (p : σ) : (R v).SeparatedBy (stationaryBoxes p) 1 :=
    ((hRS v p).symm.mono_endpoints (fun j => ⟨(hForeignNested p j).1, (hForeignNested p j).2.2⟩)).symm
  have hSHalo' (p : σ) : Disjoint layout.arena (paletteHalo (stationaryBoxes p) 1).finsetCells := by
    apply (hSHalo p).mono_right
    intro x hx
    have h := ((paletteHalo (stationaryBoxes p) 1).mem_finsetCells_iff x).mp hx
    apply ((paletteHalo (foreign p) 1).mem_finsetCells_iff x).mpr
    intro j
    have hn := hForeignNested p j
    have hj := h j
    simp only [paletteHalo] at hj ⊢
    exact ⟨by omega, by omega⟩
  have hLeadStat' (t : Slot S level len start top) (p : σ) :
      Disjoint (tube t).cells (stationaryBoxes p).cells := by
    apply (hLeadStat t p).mono_right
    intro x hx j
    exact ⟨(hForeignNested p j).1.trans (hx j).1, (hx j).2.trans_le (hForeignNested p j).2.2⟩
  obtain ⟨hRStat, hLateIn, hLate, hLatePair⟩ :=
    actualEventLateRegions_from_atlas S level len start top W order arrivalSide q mesh hMesh hPairLayout B R guardBoxes
      stationaryBoxes stationaryActual hPlainArena hRHalo' hSHalo' hRG hGB hGuard' hTubeIn hLeadApart hLeadStat' hLeadPair
      hLength hActual hRS'
  have hSepOne : Pairwise (fun v w => (R v).SeparatedBy (R w) 1) := by
    intro v w h
    obtain ⟨j, hj⟩ := hGuard' h
    have hv := hRG v j
    have hw := hRG w j
    refine ⟨j, hj.imp (fun he => ?_) (fun he => ?_)⟩ <;> omega
  have hGuardLocal (d : D) (J : HalfOpenLatticeBox 3) (hFit : J.finsetCells ⊆ direct d)
      (hPos : ∀ j, J.lower j < J.upper j)
      (hAside : if (C d).reflected 0 then J.upper 0 + (clear : ℤ) ≤ (C d).original.footprint.lower 0
        else (C d).original.footprint.upper 0 + (clear : ℤ) ≤ J.lower 0) :
      (J.guardNeighborhood guard).finsetCells ∩ B.finsetCells ⊆ (R (own d.val)).finsetCells ∧
      Disjoint ((C d).remainingG ∪ path d.val) (J.guardNeighborhood guard).finsetCells := by
    let v := own d.val
    have hWing : (L v.val 1 : ℤ) + (wing : ℤ) ≤
        (openCornerReach (f v.val) (L v.val) 1 : ℤ) + (native d.val).native.span + fineT := by
      have hsp : (wing : ℤ) ≤ ((native d.val).native.span : ℤ) :=
        Int.ofNat_le.mpr (hWingMin.trans (native d.val).native.span_min)
      have hr : (L v.val 1 : ℤ) ≤ (openCornerReach (f v.val) (L v.val) 1 : ℤ) := by
        exact_mod_cast (show L v.val 1 ≤ openCornerReach (f v.val) (L v.val) 1 by simp [openCornerReach])
      exact (add_le_add hr hsp).trans (le_add_of_nonneg_right (Int.natCast_nonneg _))
    let E : StartingColumnCollar := ⟨anchor v.val, side v.val, f v.val, L v.val, (C d).collarWidth, (C d).extensionWidth⟩
    have he : E = C d := (hCEq d).symm
    have H := (N v).startingGuard_of_selectedWidths (native d.val) (startingSlot_axis S level len start top d) B
      (C d).collarWidth (C d).extensionWidth wing nativeGuardAperture slack guard clear hg hClear hGuardAp hGuardSlack
      (hNearSel d) (hGuardWall v) (hReach v) (hSame d) (hWidthLate d) hWing
    have hc : ∀ J : HalfOpenLatticeBox 3, J.finsetCells ⊆ (C d).directBase →
        (∀ j, J.lower j < J.upper j) →
        (if (C d).reflected 0 then J.upper 0 + (clear : ℤ) ≤ (C d).original.footprint.lower 0
          else (C d).original.footprint.upper 0 + (clear : ℤ) ≤ J.lower 0) →
        (J.guardNeighborhood guard).finsetCells ∩ B.finsetCells ⊆ (R v).finsetCells ∧
        Disjoint ((C d).remainingG ∪ path d.val) (J.guardNeighborhood guard).finsetCells :=
      he ▸ H.2
    exact hc J hFit hPos hAside
  obtain ⟨hRead, hApart, hInside, hPair, hOmit, hOmitFit, hIDis, hIPair, hIIn, hRawCore, hGuardGeom⟩ :=
    selectedEventBody_geometry S level len start height B anchor side f L R omitted stationary guard clear C path lateAt
      (fun p hp j => (hPer p hp j).1) hCEq hY hZ hOrdinary hStarting hOrdFit
      (fun d => hStartFit d (hWingMin.trans (native d.val).native.span_min)) hRB hSepOne hRStat
      hLateIn hLate hLatePair hGuardLocal
  -- The regions used for the source geometry avoid the whole stationary boxes.
  let stationEnclosures := Finset.univ.biUnion (fun p => (foreign p).finsetCells)
  obtain ⟨hRFull, hLateFull, _, _⟩ :=
    actualEventLateRegions_from_atlas S level len start top W order arrivalSide q mesh hMesh hPairLayout B R guardBoxes
      foreign (fun p => (foreign p).finsetCells)
      hPlainArena hRHalo' hSHalo hRG hGB hGuard' hTubeIn hLeadApart hLeadStat hLeadPair
      hLength (fun _ => Finset.Subset.refl _) hRS
  obtain ⟨_, _, hInsideFull, _, _⟩ :=
    selectedEventBody_geometry S level len start height B anchor side f L R omitted stationEnclosures guard clear C path lateAt
      (fun p hp j => (hPer p hp j).1) hCEq hY hZ hOrdinary hStarting hOrdFit
      (fun d => hStartFit d (hWingMin.trans (native d.val).native.span_min)) hRB hSepOne hRFull
      hLateFull hLate hLatePair hGuardLocal
  have hOwn (t : Slot S level len start top) : (receive (own t)).axis = 2 ∧ (receive (own t)).side = arrivalSide t :=
    ⟨(N (own t)).axis_eq, (N (own t)).side_eq⟩
  have hFar (v : ↥S) : if (receive v).side then B.lower (receive v).axis < (R v).lower (receive v).axis
      else (R v).upper (receive v).axis < B.upper (receive v).axis := by
    change if (N v).site.side then B.lower (N v).site.axis < (R v).lower (N v).site.axis
      else (R v).upper (N v).site.axis < B.upper (N v).site.axis
    rw [(N v).axis_eq, (N v).side_eq]
    have hh := hGuardReserve v 2
    have hn := hRG v 2
    have hp : (0 : ℤ) < chartFat := Int.ofNat_lt.mpr ((Nat.zero_le reserve).trans_lt hFatR)
    cases hs : side v.val 2 <;> simp only [hs, Bool.false_eq_true, if_false, if_true] at hh ⊢ <;> omega
  obtain ⟨X, H, ports, inventory, streams, hCount, hArrayCount, hWidth, hPortApart,
    hTo, hFrom, hOrigin, hProtect, hSource, hClearPhysical, hStage⟩ :=
    solve ambient I original kind bottomGap topGap length gap countBound maxWidth oldExpansion oldA oldK
    S₀ realized C₀ hC₀ sub hSub hSubPos reverse physicalMinimum physicalClearance hGeom hRawPhysical hGlobal
    held clipIndex clips side L stationaryBoxes stationaryActual clear collarMargin arrayGap stationaryGuard
    hClearanceR hMax hStatCount hStation hClipPair hHistoryDis hHistory hCarrier hCarrierFit hStat hStatClear hPer hMargins
    hHeight hClear C omitted R guardBoxes enlargement W order fine q arrivalSide plane array banned minSpan turnMargin
    extra cut nativePlane native hMesh hPairLayout receive hRead hDirectFit hFoot hSizes hCut hApart hInside hPair hOmit
    hMeshFat hAmbient hRCut hSCut hRG hGB hStatIn hRP hSP hRNonspan hSNonspan hGuard' hSS hRS' hArena hRHalo' hSHalo'
    hOwn hFit hLength hTubeIn hLeadApart hLeadStat' hLeadPair hOmitFit hSep hDepth hRequired hFar
    hLabels hCoreWide hMeshPer hWidthR hFatR hCollarR hGuardReserve hTermNest hTurnCut hCEq
    hWidthPad hTurn hSourceWidths hSpan (fun _ => ⟨rfl, rfl, rfl⟩)
    hOld hBaseline hColDepth hLandDepth hSourceY hSourceZ hFine
    (fun t => ⟨(N (own t)).cut_inside.1.le, (N (own t)).cut_inside.2.le⟩)
    hTang hNativeDepth hWindow hWideLength hRegularMesh hArrayGap hIDis hIPair hIIn hLate hRawCore
    hPackWidth hShoulderMesh hFarRoom hActual hInterior hGuardGeom
  have hStreamArena (t : Fin streams.count) : ∃ c : T ⊕ D,
      (streams.footprint t).finsetCells ⊆ Sum.elim arena direct c := by
    obtain ⟨c, _, hFootprint⟩ := (hOrigin t).exists
    refine ⟨c, fun x hx => ?_⟩
    have h := hFootprint hx
    cases c with
    | inl z => exact (Finset.mem_sdiff.mp h).1
    | inr d => exact h
  have hForeign (t : Fin streams.count) (p : σ) :
      Disjoint (streams.footprint t).finsetCells (foreign p).finsetCells := by
    obtain ⟨c, hc⟩ := hStreamArena t
    apply Finset.disjoint_left.mpr
    intro x hx hp
    exact (Finset.mem_sdiff.mp (hInsideFull c (hc hx))).2
      (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨p, Finset.mem_univ _, hp⟩))
  have hPortPos (t : Fin streams.count) (j : Fin 3) : (streams.footprint t).lower j < (streams.footprint t).upper j := by
    change (streams.box t).lower (movie.succAbove j) < (streams.box t).upper (movie.succAbove j)
    by_cases hj : movie.succAbove j = streams.normal t
    · rw [hj]
      exact streams.normal_pos t
    · exact sub_pos.mp (streams.transverse t _ hj).1
  have hPortBase (t : Fin streams.count) : (streams.footprint t).finsetCells ⊆ B.finsetCells := by
    obtain ⟨c, hc⟩ := hStreamArena t
    exact hc.trans ((hInsideFull c).trans Finset.sdiff_subset)
  have hCrossArray (t : Fin streams.count) :
      ∃ owner : Option T, ∀ z, ∀ p : Fin (X z).count,
        (streams.footprint t).SeparatedBy (arrayFootprint movie ((X z).array p) scale)
          (ordinaryArrayPortGap owner z stationaryGuard mesh arrayGap) := by
    have hLayouts := twoSidedCohortLayout_pairwise S level len start top W order arrivalSide mesh hMesh hPairLayout
    let key (z : T) := localCohortOutputRoom order z
    let outer (z : T) := (localLayout z).room (key z)
    have hOuter (z : T) : (outer z).finsetCells ⊆ (localLayout z).arena :=
      fun x hx => Finset.mem_biUnion.mpr ⟨Sum.inl (key z), Finset.mem_univ _, hx⟩
    have hLocal (z : T) : (localLayout z).arena ⊆ layout.arena := by
      intro x hx
      have h := ProtectedNetworkLayout.sigmaFamily_arena localLayout hLayouts
      change layout.arena = _ at h
      rw [h]
      exact Finset.mem_biUnion.mpr ⟨z, Finset.mem_univ _, hx⟩
    have hRN (v : ↥S) : Disjoint (R v).finsetCells layout.arena := by
      apply ((hRHalo' v).mono_right ?_).symm
      intro x hx
      have h := ((R v).mem_finsetCells_iff x).mp hx
      apply ((paletteHalo (R v) 1).mem_finsetCells_iff x).mpr
      intro j
      have hj := h j
      simp only [paletteHalo, Nat.cast_one]
      omega
    have hDirectR (d : D) : direct d ⊆ (R (own d.val)).finsetCells := by
      intro x hx
      apply (hStartFit d (hWingMin.trans (native d.val).native.span_min)).1
      rw [hStarting d]
      exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ hx))
    have hOutside (z : T) (hDis : Disjoint (streams.footprint t).finsetCells (outer z).finsetCells)
        (p : Fin (X z).count) :
        (streams.footprint t).SeparatedBy (arrayFootprint movie ((X z).array p) scale)
          ((mesh : ℤ) + (arrayGap : ℤ)) :=
      (X z).separatedBy_of_disjoint_fullRoom (Int.ofNat_lt.mpr hMesh) ((localLayout z).roomMargins (key z))
        (streams.footprint t) (hPortPos t) hDis p
    rcases hSource t with ⟨c, i, _, _, _, _, hFit, hSame⟩ | ⟨d, k, _, _, _, hFit, _⟩
    · refine ⟨some c, fun z p => ?_⟩
      by_cases h : c = z
      · subst z
        simpa only [ordinaryArrayPortGap, if_pos rfl] using hSame p
      have hz : (some c : Option T) ≠ some z := fun h' => h (Option.some.inj h')
      simp only [ordinaryArrayPortGap, if_neg hz]
      apply hOutside z _ p
      apply Finset.disjoint_left.mpr
      intro x hx hx'
      have hLocalX := (hOuter z) hx'
      have hWhole := (hLocal z) hLocalX
      rcases Finset.mem_union.mp (Finset.mem_sdiff.mp (hFit hx)).1 with h | h
      · obtain ⟨slot, _, hs⟩ := Finset.mem_biUnion.mp h
        exact Finset.disjoint_left.mp (hRN (own slot)) (hIIn slot (Finset.mem_union_left _ hs)) hWhole
      · rcases Finset.mem_union.mp h with h | h
        · obtain ⟨slot, _, hs⟩ := Finset.mem_biUnion.mp h
          exact Finset.disjoint_left.mp (hRN (own slot.val)) (hIIn slot.val (Finset.mem_union_right _ hs)) hWhole
        · rcases Finset.mem_union.mp h with h | h
          · have hNot : c ≠ z := fun e => hz (congrArg some e)
            have hSub : (localLayout c).innerNetwork ⊆ (localLayout c).arena := by
              rw [← ((localLayout c).partition (Int.natCast_pos.mpr hMesh)).2]
              exact Finset.subset_union_right
            exact Finset.disjoint_left.mp (hLayouts hNot) (hSub h) hLocalX
          · obtain ⟨slot, _, hs⟩ := Finset.mem_biUnion.mp h
            have hSub : (lead slot.val).finsetCells ⊆ (tube slot.val).finsetCells :=
              ((nativeWideLead_shell _ _ _ _ (hLength slot.val)).nested (Int.natCast_nonneg mesh)).finsetCells_subset
            exact Finset.disjoint_left.mp (hLeadApart slot.val) hWhole (hSub hs)
    · refine ⟨none, fun z p => ?_⟩
      have hn : (none : Option T) ≠ some z := by simp
      simpa only [ordinaryArrayPortGap, if_neg hn] using hOutside z
        ((hRN (own d.val)).mono (hFit.trans (hDirectR d)) ((hOuter z).trans (hLocal z))) p
  refine ⟨X, H, ports, inventory, streams, hCount, hArrayCount, hWidth, hPortApart,
    hTo, hFrom, hOrigin, hProtect, hSource, fun t p => (hForeign t p).mono_right
      ((hForeignNested p).finsetCells_subset),
    fun t p => B.separatedBy_of_disjoint_clippedGuard (stationaryBoxes p) stationaryGuard
      (hPortBase t) (hPortPos t) (hSP p) (hForeign t p), ?_, hCrossArray, hClearPhysical, hStage⟩
  have hRawBox (v : ↥S) : (A v.val).footprint = Fbox v.val := by
    apply openCornerArenas_recovers_footprint
    intro j
    have hG := hGeom v.val ((mem_regularPhysicalMovieBandInventory I original movie kind sub v.val).mp v.property).1.1
    exact (Int.toNat_of_nonneg (sub_nonneg.mpr (hG.nested (movie.succAbove j)).2.1)).symm
  have hRawPos (v : ↥S) (j : Fin 3) : (Fbox v.val).lower j < (Fbox v.val).upper j := by
    have hG := hGeom v.val ((mem_regularPhysicalMovieBandInventory I original movie kind sub v.val).mp v.property).1.1
    exact sub_pos.mp ((Int.natCast_pos.mpr hPhysicalPos).trans_le (hG.minimum_width (movie.succAbove j)))
  have hRawIn (v : ↥S) : (Fbox v.val).IsNestedIn (R v) := by
    rw [← hRawBox v]
    exact hTermNest v 0
  have hCollarRaw (d : D) : (C d).original.footprint = Fbox (own d.val).val :=
    (congrArg (fun X : StartingColumnCollar => X.original.footprint) (hCEq d)).trans (hRawBox (own d.val))
  let rawGuard (v : ↥S) := B.clippedGuard (Fbox v.val) stationaryGuard
  have hAgainstOther (v w : ↥S) (hne : v ≠ w) :
      Disjoint (guardBoxes v).finsetCells (rawGuard w).finsetCells := by
    apply B.disjoint_clippedGuard_of_separated (Fbox w.val) stationaryGuard
    have hn (j : Fin 3) : (guardBoxes w).lower j ≤ (Fbox w.val).lower j ∧
        (Fbox w.val).upper j ≤ (guardBoxes w).upper j :=
      ⟨(hRG w j).1.trans (hRawIn w j).1, (hRawIn w j).2.2.trans (hRG w j).2.2⟩
    exact HalfOpenLatticeBox.SeparatedBy.lower_gap ((hGuard hne).symm.mono_endpoints hn).symm
      (le_max_right _ _)
  have hOwnSlot (t : Slot S level len start top)
      (ht : (own t).val ∈ parkedBandPorts S start height level len) : t ∈ startingCollarSlots S level len start top :=
    slot_mem_startingCollar_of_topActive S level len start height t ht
  have hCollarWidth (d : D) (k : Fin 2) : stationaryGuard ≤ (C d).collarWidth k := by
    fin_cases k
    · exact (le_max_left _ _).trans (hWidths d 1).1
    · exact (le_max_left _ _).trans (hWidths d 2).1
  have hStartIn (d : D) :
      Disjoint ((C d).remainingG ∪ path d.val) (rawGuard (own d.val)).finsetCells := by
    change Disjoint ((C d).remainingG ∪ path d.val) (B.clippedGuard (Fbox (own d.val).val) stationaryGuard).finsetCells
    rw [← hCollarRaw d, Finset.disjoint_union_left]
    refine ⟨(C d).remainingG_disjoint_originalGuard B stationaryGuard (hCollarWidth d), ?_⟩
    let hAxis := startingSlot_axis S level len start top d
    let Z := (native d.val).reindexAxis hAxis
    have hWing : wing ≤ Z.native.span := by
      change wing ≤ ((native d.val).reindexAxis hAxis).native.span
      rw [(FixedApertureBentExit.reindexAxis_readback (native d.val) hAxis).2.1]
      exact hWingMin.trans (native d.val).native.span_min
    have hf : (C d).footprintWidth 1 = f (own d.val).val 1 :=
      congrArg (fun X : StartingColumnCollar => X.footprintWidth 1) (hCEq d)
    have hL : (C d).carrierWidth 1 = L (own d.val).val 1 :=
      congrArg (fun X : StartingColumnCollar => X.carrierWidth 1) (hCEq d)
    have hY' := hY d
    rw [hf, hL] at hY'
    have hS := (Nat.add_le_add_left (hCollarWidth d 0) _).trans hY'
    have hi := Z.startingNativePath_disjoint_originalGuard (R (own d.val)) B wing (nativePlane (own d.val))
      hWing (C d).collarWidth (C d).extensionWidth stationaryGuard hY' hS
    change Disjoint (Z.nativePathCore (R (own d.val)) wing (nativePlane (own d.val)))
      (B.clippedGuard ((⟨anchor (own d.val).val, side (own d.val).val, f (own d.val).val, L (own d.val).val,
          (C d).collarWidth, (C d).extensionWidth⟩ : StartingColumnCollar).original.footprint)
        stationaryGuard).finsetCells at hi
    unfold Z at hi
    rw [← hCEq d, FixedApertureBentExit.reindexAxis_nativePathCore] at hi
    exact hi
  have hLeadOwn (t : Slot S level len start top)
      (ht : (own t).val ∈ parkedBandPorts S start height level len) :
      (tube t).SeparatedBy (Fbox (own t).val) (stationaryGuard : ℤ) := by
    let d : D := ⟨t, hOwnSlot t ht⟩
    have hf : (C d).footprintWidth 2 = f (own t).val 2 :=
      congrArg (fun X : StartingColumnCollar => X.footprintWidth 2) (hCEq d)
    have hL : (C d).carrierWidth 2 = L (own t).val 2 :=
      congrArg (fun X : StartingColumnCollar => X.carrierWidth 2) (hCEq d)
    have hZ' := hZ d
    rw [hf, hL] at hZ'
    have hh := Int.ofNat_le.mpr ((Nat.add_le_add_left (hCollarWidth d 1) _).trans hZ')
    have hReach2 := hReach (own t) 2
    change (L (own t).val 2 : ℤ) ≤ (N (own t)).hi 2 at hReach2
    have hSize : (f (own t).val 2 : ℤ) = (Fbox (own t).val).upper 2 - (Fbox (own t).val).lower 2 :=
      Int.toNat_of_nonneg (sub_nonneg.mpr (hRawPos (own t) 2).le)
    push_cast at hh
    apply nativeWideLead_separatedFromPhysical
    change if side (own t).val 2 then (R (own t)).lower 2 + (stationaryGuard : ℤ) ≤ (Fbox (own t).val).lower 2
      else (Fbox (own t).val).upper 2 + (stationaryGuard : ℤ) ≤ (R (own t)).upper 2
    cases hs : side (own t).val 2 <;>
      simp only [R, NativeOwnerReceiver.box, openCornerBox, anchor, openCornerAnchor, hs, if_true,
        if_false, Bool.false_eq_true] <;> omega
  have hInner (z : T) : (localLayout z).innerNetwork ⊆ layout.arena := by
    have hn : (localLayout z).innerNetwork ⊆ (localLayout z).arena := by
      rw [← ((localLayout z).partition (Int.natCast_pos.mpr hMesh)).2]
      exact Finset.subset_union_right
    intro x hx
    have h := ProtectedNetworkLayout.sigmaFamily_arena localLayout
      (twoSidedCohortLayout_pairwise S level len start top W order arrivalSide mesh hMesh hPairLayout)
    change layout.arena = _ at h
    rw [h]
    exact Finset.mem_biUnion.mpr ⟨z, Finset.mem_univ _, hn hx⟩
  have hRegular (z : T) (v : ↥S) (hv : v.val ∈ parkedBandPorts S start height level len) :
      Disjoint (arena z) (rawGuard v).finsetCells := by
    have hSlot (t : Slot S level len start top) :
        Disjoint (slotTrimmedInput S level len start top F carrier C t ∪ path t) (rawGuard v).finsetCells := by
      by_cases he : own t = v
      · have hst := hOwnSlot t (he.symm ▸ hv)
        let d : D := ⟨t, hst⟩
        have hd := hStartIn d
        change Disjoint ((C d).remainingG ∪ path t) (rawGuard (own t)).finsetCells at hd
        rw [he] at hd
        simpa only [slotTrimmedInput, dif_pos hst, d] using hd
      · exact (hAgainstOther (own t) v he).mono_left
          ((hIIn t).trans (hRG (own t)).finsetCells_subset)
    apply Finset.disjoint_left.mpr
    intro x hx hz
    rcases Finset.mem_union.mp hx with hx | hx
    · obtain ⟨t, _, ht⟩ := Finset.mem_biUnion.mp hx
      exact Finset.disjoint_left.mp (hSlot t) (Finset.mem_union_left _ ht) hz
    · rcases Finset.mem_union.mp hx with hx | hx
      · obtain ⟨t, _, ht⟩ := Finset.mem_biUnion.mp hx
        exact Finset.disjoint_left.mp (hSlot t.val) (Finset.mem_union_right _ ht) hz
      · rcases Finset.mem_union.mp hx with hx | hx
        · have hSub := B.clippedGuard_in_receiverHalo (Fbox v.val) stationaryGuard (hRawIn v)
          have hx' := (((R v).guardNeighborhood (stationaryGuard : ℤ)).mem_finsetCells_iff x).mp (hSub hz)
          have hxHalo : x ∈ (paletteHalo (R v) (stationaryGuard + 1)).finsetCells := by
            apply ((paletteHalo (R v) (stationaryGuard + 1)).mem_finsetCells_iff x).mpr
            intro j
            have h := hx' j
            simp only [HalfOpenLatticeBox.guardNeighborhood, paletteHalo, Nat.cast_add, Nat.cast_one] at h ⊢
            exact ⟨by omega, by omega⟩
          exact Finset.disjoint_left.mp (hRHalo v) (hInner z hx) hxHalo
        · obtain ⟨t, _, ht⟩ := Finset.mem_biUnion.mp hx
          have hSub : (lead t.val).finsetCells ⊆ (tube t.val).finsetCells :=
            ((nativeWideLead_shell _ _ _ _ (hLength t.val)).nested (Int.natCast_nonneg mesh)).finsetCells_subset
          by_cases he : own t.val = v
          · have hs := hLeadOwn t.val (he.symm ▸ hv)
            change (tube t.val).SeparatedBy (Fbox (own t.val).val) (stationaryGuard : ℤ) at hs
            rw [he] at hs
            exact Finset.disjoint_left.mp (B.disjoint_clippedGuard_of_separated (Fbox v.val) stationaryGuard hs)
              (hSub ht) hz
          · exact Finset.disjoint_left.mp (hAgainstOther (own t.val) v he)
              ((hTubeIn t.val).finsetCells_subset (hSub ht)) hz
  intro t p hp
  let v : ↥S := ⟨p, (Finset.mem_filter.mp hp).1⟩
  apply B.separatedBy_of_disjoint_clippedGuard (Fbox p) stationaryGuard (hPortBase t) (hPortPos t) (hRawPos v)
  rcases hSource t with ⟨z, i, _, _, _, _, hFit, _⟩ | ⟨d, k, _, _, _, hFit, hAside⟩
  · exact (hRegular z v hp).mono_left (hFit.trans Finset.sdiff_subset)
  · by_cases he : own d.val = v
    · rw [hCollarRaw d, he] at hAside
      exact B.disjoint_clippedGuard_of_separated (Fbox p) stationaryGuard
        (HalfOpenLatticeBox.SeparatedBy.lower_gap hAside (Int.ofNat_le.mpr hClearStation))
    · apply (hAgainstOther (own d.val) v he).mono_left
      apply hFit.trans
      intro x hx
      apply (hRG (own d.val)).finsetCells_subset
      apply (hStartFit d (hWingMin.trans (native d.val).native.span_min)).1
      rw [hStarting d]
      exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ hx))

/-- The same event certificate with the original parameter order. -/
theorem exists_uniformShoulderedSelectedWallRealizedEvent_four {P : Finset (Box 4)}
    (hP : TwoAxisCondition P) (movie : Fin 4) : selectedWallStatement P movie false := by
  classical
  obtain ⟨Dq, hDq, solve⟩ := exists_uniformShoulderedSelectedWallRealizedEvent_sourceCountsFirst_four hP movie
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
