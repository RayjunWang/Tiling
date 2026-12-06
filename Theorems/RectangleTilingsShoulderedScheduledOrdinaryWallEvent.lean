import Theorems.RectangleTilingsShoulderedConstructedWallEvent
import Theorems.RectangleTilingsExactTopEventGuards
import Theorems.RectangleTilingsActualHoldingRoomReadback
import Theorems.RectangleTilingsEventArrayRoomRegistry
import Theorems.RectangleTilingsOrdinaryHeldStationaryRegistry
import Theorems.RectangleTilingsSelectedEventBodyGeometry
import Theorems.RectangleTilingsSelectedLateAtlasGeometry
import Theorems.RectangleTilingsOrientedActualEventInputs
import Theorems.RectangleTilingsReflectedWallEvent
import Theorems.RectangleTilingsWallActualNativeEventCertificates
import Theorems.RectangleTilingsUniformRealizedScheduledEvent
import Theorems.RectangleTilingsActualNativeEventCertificates
import Theorems.RectangleTilingsWallEventSourceOrder

/-! Fill a literal scheduled ordinary event with its actual native exits and rooms. -/
set_option autoImplicit false
set_option maxHeartbeats 21000000
set_option maxRecDepth 22500
noncomputable section

namespace ContinuousRectangleTilings.LiteralCohortTags

open ProjectedArray RectilinearNetworkSkeleton PrivateCohortComb

/-- The scheduled local event compiler after all common scalar choices. -/
abbrev ShoulderedScheduledEventAtScalars (P : Finset (Box 4)) (movie : Fin 4) (M : ℕ+)
    (width minimum lower upper aperture : ℕ) (guard sourceRadius : ℤ) (collarCutoff : ℕ)
    (need : ℕ → Fin 3 → ℕ) (period : ℕ+)
    (reserve scale KH nativeFat periodicFat K receiverAperture pad fineT maxPorts
      stationaryBound arrayBound regularFat regularClear packetGap receiverDepth chartFat nativeGap nativeDepth bound : ℕ) : Prop :=
      ∀ {ι σ κ : Type} [DecidableEq ι] [Fintype σ]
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
        (_hSeparated : (I : Set ι).Pairwise fun p q => (original p).SeparatedBy (original q) (physicalClearance : ℤ))
        (_hGlobal : finiteRegionCharge P (ambient.finsetCells \ realized.rawPhysical) = 0)
        (held : ArrayBoundary P movie scale) (clipIndex : Finset κ) (clips : κ → PeriodicMovieClip M movie)
        (stationaryBoxes : σ → HalfOpenLatticeBox 3) (stationaryActual : σ → Finset (Site 3))
        (long : σ → Fin 3) (clear collarMargin arrayGap stationaryGuard : ℕ),
      let S := regularPhysicalMovieBandInventory I original movie kind sub
      let V := ↥S
      let B := projectedLatticeBox ambient movie
      let start := sub.lower
      let height := sub.width
      let top := start + (height : ℤ)
      let center := sub.lower + sub.upper
      let len (p : ι) := ((original p).upper movie - (original p).lower movie).toNat
      let level (p : ι) := if reverse then center - ((original p).lower movie + (len p : ℤ)) else (original p).lower movie
      let Fbox (p : ι) := projectedLatticeBox (original p) movie
      let lanes := clipIndex.biUnion (fun p => (clips p).footprint.finsetCells)
      let stationary := Finset.univ.biUnion stationaryActual
      let T := Cut S level len start top
      let D := ↥(startingCollarSlots S level len start top)
      let slots := Slot S level len start top
      let physical := (realized.wrappedPhysical ∩ extrudedRegion movie start height B.finsetCells) ∪
        extrudedRegion movie start height (held.footprintSupport ∪ lanes)
      reserve < physicalClearance → I.card ≤ maxPorts → Fintype.card σ ≤ stationaryBound →
      stationary = realized.eventRunStationary C₀ ∪ (held.footprintSupport ∪ lanes) →
      (clipIndex : Set κ).PairwiseDisjoint (fun p => (clips p).footprint.finsetCells) →
      Disjoint held.footprintSupport lanes →
      held.footprintSupport ∪ lanes ⊆ B.finsetCells \
        ((parkedBandPorts S start height level len).biUnion (fun p => (Fbox p).finsetCells) ∪ realized.eventRunStationary C₀) →
      (M : ℕ) ∣ height → (guard : ℤ) ≤ clear → stationaryGuard ≤ clear →
      ∀ (enlargement nodeAperture collarReserve slack landingDepth margin stationaryWidth minimumLead roomMargin : ℕ)
        (compartment : T → HalfOpenLatticeBox 3),
      let mesh := wideNativeGridScale fineT enlargement
      let extCount := Fintype.card σ * stationaryWidth
      let banBound := maxPorts * maxWidth + extCount
      let extra := paddedWideLandingBudget fineT enlargement nodeAperture (2 * maxPorts) banBound
      let travel := extra + 4 * fineT + landingDepth
      let carrierMargin := max nodeAperture collarReserve
      let rawWidth := 2 * maxWidth + carrierMargin + (M : ℕ) + travel + 2 * nodeAperture + 2 * mesh + 2 +
        2 * stationaryGuard
      let nSlots := Fintype.card slots
      let nCuts := Fintype.card T
      let size := max rawWidth stationaryWidth
      let nObs := Fintype.card V + Fintype.card σ
      let deck := nCuts + nObs * size + nSlots * rawWidth + (nSlots + nCuts)
      let spine := 1 + nObs * size + (nSlots + nCuts)
      let combReserve (j : Fin 3) := if j = 0 then deck else if j = 2 then spine else 0
      let inset := (chartFat : ℤ) + gridPitch mesh
      let outerDepth := minimumLead + (Fintype.card V * rawWidth + Fintype.card σ * stationaryWidth + nSlots + 1) *
        (4 * mesh) + 3 * mesh
      let radius := 2 * maxWidth + carrierMargin + (M : ℕ) + travel + nodeAperture + mesh + outerDepth + (nodeAperture + mesh)
      let growth := (radius : ℤ) + 2 * (mesh : ℤ)
      let required := ((((32 * 32) ^ 3 + 54) * projectedOutletWindowWidth M scale K packetGap : ℕ) : ℤ)
      let statHalo (p : σ) := paletteHalo (B.clippedGuard (stationaryBoxes p) stationaryGuard) 1
      receiverAperture ≤ nodeAperture → nodeAperture ≤ pad → reserve < nodeAperture →
      max (nativeFat + 2 * reserve) minimum ≤ nodeAperture →
      max (max aperture collarMargin) periodicFat ≤ physicalMinimum →
      14 * fineT + 3 * pad ≤ physicalMinimum →
      (∀ j, max stationaryGuard (max periodicFat (need clear j)) +
        endpointAvoidanceWidth 24 M receiverAperture + (nodeAperture + slack) ≤ collarReserve) →
      collarMargin ≤ slack → nativeFat + 2 * reserve ≤ slack →
      guard ≤ (nodeAperture : ℤ) → guard ≤ (slack : ℤ) →
      required < (margin : ℤ) → required < (chartFat : ℤ) →
      scale * M + packetGap ≤ landingDepth → margin ≤ landingDepth → mesh ≤ margin →
      scale * period + nativeGap + 2 * reserve ≤ landingDepth →
      chartFat ≤ margin → margin ≤ collarReserve → inset + mesh ≤ (collarReserve : ℤ) →
      2 * (radius + 2 * mesh) + 1 ≤ physicalClearance → radius + 4 * mesh ≤ physicalClearance →
      growth + inset ≤ (physicalClearance : ℤ) →
      2 * ((scale * M + packetGap : ℕ) : ℤ) + growth + growth ≤ (physicalClearance : ℤ) →
      max 1 (stationaryGuard : ℤ) + growth + growth ≤ (physicalClearance : ℤ) →
      sub.upper - sub.lower ≤ (physicalClearance : ℤ) →
      (∀ j ≠ movie, 2 * ((radius : ℤ) + 2 * mesh) + 1 ≤ ambient.upper j - ambient.lower j) →
      (∀ p, stationaryActual p ⊆ (stationaryBoxes p).finsetCells) →
      (∀ p, (stationaryBoxes p).IsNestedIn B) →
      (∀ v : V, ∀ p, (Fbox v.val).SeparatedBy (stationaryBoxes p) (growth + 1 + (stationaryGuard : ℤ))) →
      (∀ p j, j ≠ long p → (statHalo p).upper j - (statHalo p).lower j ≤ (stationaryWidth : ℤ)) →
      (∀ z : T, start + (max lower minimum : ℕ) ≤ z.val ∧ z.val + (upper : ℤ) ≤ top) →
      max mesh (nativeDepth + 2 * reserve) ≤ minimumLead → inset ≤ (minimumLead : ℤ) →
      (∀ j, 2 * (chartFat : ℤ) + ((combReserve j : ℤ) + 2) * gridPitch mesh ≤ B.upper j - B.lower j) →
      (∀ z j, B.lower j + inset ≤ (compartment z).lower j ∧ (compartment z).upper j + inset ≤ B.upper j) →
      (∀ z j, 2 * (roomMargin : ℤ) + ((nCuts : ℤ) + (nObs * size + nSlots : ℕ) + 3) * gridPitch mesh ≤
        (compartment z).upper j - (compartment z).lower j) →
      chartFat ≤ mesh → (∀ j, (chartFat : ℤ) ≤ B.upper j - B.lower j) →
      StationaryAtlasCuts B 0 mesh chartFat stationaryBoxes →
      (∀ p j, (stationaryBoxes p).lower j < (stationaryBoxes p).upper j) →
      (∀ p, ProjectedRodExterior.NonspanningTwo B (stationaryBoxes p)) →
      (Pairwise fun p r => (stationaryBoxes p).SeparatedBy (stationaryBoxes r) 1) →
      (receiverDepth : ℤ) ≤ chartFat →
      minimum ≤ mesh → 4 * reserve + (M : ℕ) ≤ chartFat → reserve < chartFat → reserve ≤ collarMargin →
      (projectedOutletWindowWidth period scale KH nativeGap : ℤ) + 2 * (reserve : ℤ) ≤ mesh →
      regularFat + 2 * reserve ≤ mesh → regularClear + 2 * reserve ≤ arrayGap →
      footprintPackingWidth (M : ℕ) scale arrayGap arrayBound ≤ mesh →
      ordinaryCohortShoulderMesh M period sourceRadius collarCutoff stationaryGuard maxPorts arrayBound reserve scale KH
        nativeFat regularFat regularClear nativeGap nativeDepth arrayGap ≤ mesh →
      stationaryGuard ≤ mesh →
      (∀ p, FiniteRegionTiling (deleteAxisPalette P movie) ((stationaryBoxes p).finsetCells \ stationaryActual p)) →
      ∃ (room : T → HalfOpenLatticeBox 3) (localArrays : T → ArrayBoundary P movie scale)
        (ports : Finset (Site 4)) (inventory : ArrayBoundary P movie scale)
        (streams : LiteralMoviePorts M movie top (width + (M : ℕ)) (Fintype.card (T ⊕ D) * max (2 * bound) 2) true ports),
      top = sub.upper ∧ nCuts ≤ 2 * maxPorts ∧
      streams.count ≤ 4 * maxPorts * max (2 * bound) 2 ∧
      inventory.carriers.card ≤ 2 * maxPorts * arrayBound ∧
      inventory.carriers = Finset.univ.biUnion (fun z => (localArrays z).carriers) ∧
      inventory.footprintSupport = Finset.univ.biUnion (fun z => (localArrays z).footprintSupport) ∧
      (∀ z p, p ∈ (localArrays z).carriers → inventory.atom p = (localArrays z).atom p ∧
        ((localArrays z).atom p).height = (z.val - start).toNat) ∧
      (∀ z, (room z).IsNestedIn (compartment z) ∧ (localArrays z).footprintSupport ⊆ (room z).finsetCells) ∧
      (∀ z j, (room z).upper j - (room z).lower j = (mesh : ℤ) ∧
        (mesh : ℤ) ∣ (room z).lower j ∧ (mesh : ℤ) ∣ (room z).upper j) ∧
      (Pairwise fun z u => (room z).SeparatedBy (room u) (mesh : ℤ)) ∧
      (∀ t j, j ≠ streams.normal t → (width : ℤ) ≤ (streams.box t).upper j - (streams.box t).lower j) ∧
      (Pairwise fun t u => (streams.footprint t).SeparatedBy (streams.footprint u) guard) ∧
      (∀ t, EventStreamProtectionWithFar B movie (streams.box t) (streams.normal t) reserve stationaryGuard guard) ∧
      (∀ z, (localArrays z).carriers.card ≤ arrayBound ∧
        (∀ p ∈ (localArrays z).carriers, ∀ j,
          (room z).lower j + (arrayGap : ℤ) ≤ (arrayFootprint movie ((localArrays z).atom p) scale).lower j ∧
          (arrayFootprint movie ((localArrays z).atom p) scale).upper j + (arrayGap : ℤ) ≤ (room z).upper j) ∧
        ((localArrays z).carriers : Set (ArrayCarrier P)).Pairwise fun p q =>
          (arrayFootprint movie ((localArrays z).atom p) scale).SeparatedBy
            (arrayFootprint movie ((localArrays z).atom q) scale) (arrayGap : ℤ)) ∧
      (∀ t p, Disjoint (streams.footprint t).finsetCells (stationaryBoxes p).finsetCells) ∧
      (∀ t p, (streams.footprint t).SeparatedBy (stationaryBoxes p) (stationaryGuard : ℤ)) ∧
      (∀ t, ∀ p ∈ parkedBandPorts S start height level len,
        (streams.footprint t).SeparatedBy (Fbox p) (stationaryGuard : ℤ)) ∧
      (∀ t, ∃ owner : Option T, ∀ z, ∀ p ∈ (localArrays z).carriers,
        (streams.footprint t).SeparatedBy (arrayFootprint movie ((localArrays z).atom p) scale)
          (ordinaryArrayPortGap owner z stationaryGuard mesh arrayGap)) ∧
      Disjoint (if reverse then reflectRegion movie center ports else ports) physical ∧
      (if reverse then
        let R := streams.reflect center
        (∀ t j, j ≠ R.normal t → (width : ℤ) ≤ (R.box t).upper j - (R.box t).lower j) ∧
        (Pairwise fun t u => (R.footprint t).SeparatedBy (R.footprint u) guard) ∧
        (∀ t, EventStreamProtectionWithFar B movie (R.box t) (R.normal t) reserve stationaryGuard guard) ∧
        (∀ t p, Disjoint (R.footprint t).finsetCells (stationaryBoxes p).finsetCells) ∧
        (∀ t p, (R.footprint t).SeparatedBy (stationaryBoxes p) (stationaryGuard : ℤ)) ∧
        (∀ t, ∀ p ∈ parkedBandPorts S start height level len,
          (R.footprint t).SeparatedBy (Fbox p) (stationaryGuard : ℤ)) ∧
        (∀ t, ∃ owner : Option T, ∀ z, ∀ p ∈ (localArrays z).carriers,
          (R.footprint t).SeparatedBy (arrayFootprint movie ((localArrays z).atom p) scale)
            (ordinaryArrayPortGap owner z stationaryGuard mesh arrayGap)) ∧
        PositiveArrayStage B.finsetCells (inventory.reflectHeight height) (ArrayBoundary.empty P movie scale)
          (physical ∪ reflectRegion movie center ports) start height
      else
        PositiveArrayStage B.finsetCells (ArrayBoundary.empty P movie scale) inventory (physical ∪ ports) start height)

private abbrev scheduledWallStatement (P : Finset (Box 4)) (movie : Fin 4) (sourceFirst : Bool) : Prop :=
    ∃ Dq : ℕ, 0 < Dq ∧ ∀ (M : ℕ+) (_hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)),
    Dq ≤ (M : ℕ) → ∀ floor : ℕ, ∃ width : ℕ, 0 < width ∧ floor ≤ width ∧ ∀ (guard : ℤ), 0 ≤ guard →
    ∃ qMinimum : ℕ, 0 < qMinimum ∧
    ∃ minimum lower upper ordinaryTime ordinaryTransverse aperture : ℕ, ∃ (sourceRadius : ℤ) (collarCutoff : ℕ) (need : ℕ → Fin 3 → ℕ),
      0 < minimum ∧ 0 < lower ∧ 0 < upper ∧ 0 < ordinaryTime ∧ 0 < ordinaryTransverse ∧ 0 < aperture ∧
      0 < sourceRadius ∧ 2 * sourceRadius + (M : ℤ) + 1 ≤ (ordinaryTransverse : ℤ) ∧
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
      ShoulderedScheduledEventAtScalars P movie M width minimum lower upper aperture guard sourceRadius collarCutoff need period
        reserve scale KH nativeFat periodicFat K receiverAperture pad fineT maxPorts
        stationaryBound arrayBound regularFat regularClear packetGap receiverDepth chartFat nativeGap nativeDepth bound)

/-- The literal scheduled band determines the native guards, exit paths,
regular cohort combs, source streams and grouped array rooms. The same
construction works in either time orientation. -/
theorem exists_uniformShoulderedScheduledOrdinaryWallEvent_sourceCountsFirst_four {P : Finset (Box 4)}
    (hP : TwoAxisCondition P) (movie : Fin 4) : scheduledWallStatement P movie true := by
  classical
  obtain ⟨Dq, hDq, solve⟩ := exists_uniformShoulderedConstructedWallRealizedEvent_sourceCountsFirst_four hP movie
  refine ⟨Dq, hDq, fun M hM hDM floor => ?_⟩
  obtain ⟨width, hWide, hFloor, solve⟩ := solve M hM hDM floor
  refine ⟨width, hWide, hFloor, fun guard hg => ?_⟩
  obtain ⟨qMinimum, hQM, minimum, lower, upper, ordinaryTime, ordinaryTransverse, aperture, sourceRadius, collarCutoff, need,
    hMin, hLo, hUp, hOrd, hTransverse, hAperture, hRadius, hTransWidth, hNeed, hNeedEq,
    c, d, period, hCD, hc, hd, hMP, hPeriod, solve⟩ := solve guard hg
  refine ⟨qMinimum, hQM, minimum, lower, upper, ordinaryTime, ordinaryTransverse, aperture, sourceRadius, collarCutoff, need,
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
  intro ι σ κ _ _ ambient I original kind bottomGap topGap length gap countBound maxWidth oldExpansion oldA oldK
    S₀ realized C₀ hC₀ sub hSub hSubPos reverse physicalMinimum physicalClearance hGeom hSeparated hGlobal
    held clipIndex clips stationaryBoxes stationaryActual long clear collarMargin arrayGap stationaryGuard
    S V B start height top center len level Fbox lanes stationary T D slots physical
    hClearanceR hMax hStatCount hStation hClipPair hHistoryDis hHistory hHeight hClear hClearStation
    enlargement nodeAperture collarReserve slack landingDepth margin stationaryWidth minimumLead roomMargin compartment
    mesh extCount banBound extra travel carrierMargin rawWidth nSlots nCuts size nObs deck spine combReserve inset
    outerDepth radius growth required statHalo
    hNodeAp hNodePad hReserveAp hWallFat hPhysicalMin hOpeningMin hCollarBudget
    hSlackCollar hSlackNative hGuardAp hGuardSlack hRequiredMargin hRequiredChart hLandRec hLandMargin hMarginMesh hLandBudget
    hLateMargin hMarginCollar hInsetCollar hGap hGapWall hPhysInset hPhysPair hPhysGuard hBand hAmbientGrowth
    hActual hStatIn hStationRaw hStationWidth hCutPad hLeadMin hMinInset hComb hComp hCompWidth
    hMeshFat hAmbient hSCut hSP hSNonspan hSS hDepth hCoreWide hWidthR hFatR hCollarR
    hWindow hRegularMesh hArrayGap hPackWidth hShoulderMesh hFarMesh hInterior
  let f (p : ι) (j : Fin 3) := ((Fbox p).upper j - (Fbox p).lower j).toNat
  let wing := wideNativeGridWing fineT enlargement
  have hTop : sub.lower + (sub.width : ℤ) = sub.upper := by rw [sub.width_cast]; omega
  have hAP : 0 < nodeAperture := by omega
  have hAT : nodeAperture ≤ fineT := hNodePad.trans hPadT
  have hMesh : 0 < mesh := (hAP.trans_le hAT).trans_le (wideNativeGridScale_ge fineT enlargement)
  let foreign (p : σ) := B.clippedGuard (stationaryBoxes p) stationaryGuard
  have hForeignBoxes (p : σ) : (stationaryBoxes p).IsNestedIn (foreign p) ∧ (foreign p).IsNestedIn B :=
    B.clippedGuard_nested (stationaryBoxes p) stationaryGuard (hStatIn p)
  have hForeignActual (p : σ) : stationaryActual p ⊆ (foreign p).finsetCells :=
    (hActual p).trans (hForeignBoxes p).1.finsetCells_subset
  have hForeignRaw (v : V) (p : σ) : (Fbox v.val).SeparatedBy (foreign p) (growth + 1) :=
    B.separatedBy_clippedGuard (stationaryBoxes p) stationaryGuard (hStationRaw v p)
  obtain ⟨Lall, sideAll, G, hL, hRawWidth, hFG, hCuts, hNear, hFar, hAway, hCopy, hGrow, hPair, hGS,
    hCar, hCarPair, hCarFit, hStat, hTurnCut, native, coarse, hCoarse, hInj, hBend, hWindowLocal⟩ :=
    exists_exactTopEventGuards M fineT pad nodeAperture enlargement maxPorts maxWidth stationaryWidth
      reserve collarReserve landingDepth outerDepth hAP hAT hNodePad hReserveAp ambient original I movie kind sub reverse
      physicalMinimum physicalClearance foreign stationaryActual long top hTop hStationWidth hMax hOpeningMin
      hGap hGapWall hBand hAmbientGrowth hGeom hSeparated hForeignActual (fun p => (hForeignBoxes p).2) hForeignRaw
  let L (v : V) := Lall v.val
  let side (v : V) := sideAll v.val
  let a (p : ι) := openCornerAnchor (Fbox p) (sideAll p)
  let A (p : ι) := openCornerArenas (a p) (sideAll p) (f p) (Lall p)
  let F (p : ι) := (A p).footprint.finsetCells
  let carrier (p : ι) := (A p).carrier.finsetCells
  let own := eventOwner S level len start top
  have hCarrier v : carrier v.val = (openCornerArenas (openCornerAnchor (Fbox v.val) (side v))
      (side v) (f v.val) (L v)).carrier.finsetCells := rfl
  have hCarrierPair : (S : Set ι).PairwiseDisjoint carrier := by
    intro p hp q hq hne
    change Disjoint (carrier p) (carrier q)
    rw [hCarrier (⟨p, hp⟩ : V), hCarrier (⟨q, hq⟩ : V)]
    exact hCarPair (show (⟨p, hp⟩ : V) ≠ ⟨q, hq⟩ from fun h => hne (congrArg Subtype.val h))
  have hCarrierFit (p : ι) (hp : p ∈ S) :
      carrier p ⊆ B.finsetCells ∧ Disjoint (carrier p) stationary := by
    let v : V := ⟨p, hp⟩
    rw [show p = v.val by rfl, hCarrier v]
    exact hCarFit v
  have hPer (p : ι) (hp : p ∈ S) (j : Fin 3) : f p j ≤ Lall p j ∧ (M : ℕ) ∣ Lall p j := by
    let v : V := ⟨p, hp⟩
    exact ⟨(Nat.le_add_right _ _).trans (hL v j).2.1, (hL v j).1⟩
  have hMem (v : V) := (mem_regularPhysicalMovieBandInventory I original movie kind sub v.val).mp v.property
  have hSize (v : V) (j : Fin 3) : (f v.val j : ℤ) = (Fbox v.val).upper j - (Fbox v.val).lower j :=
    Int.toNat_of_nonneg (sub_nonneg.mpr ((hGeom v.val (hMem v).1.1).nested (movie.succAbove j)).2.1)
  have hPhysicalWidths (v : V) (j : Fin 3) : physicalMinimum ≤ f v.val j := by
    apply Int.ofNat_le.mp
    rw [hSize]
    exact (hGeom v.val (hMem v).1.1).minimum_width (movie.succAbove j)
  have hFoot (v : V) : F v.val = (Fbox v.val).finsetCells := by
    apply congrArg HalfOpenLatticeBox.finsetCells
    exact openCornerArenas_recovers_footprint (Fbox v.val) (sideAll v.val) (f v.val) (Lall v.val) (fun j => (hSize v j).symm)
  have hHistory' : held.footprintSupport ∪ lanes ⊆
      B.finsetCells \ ((parkedBandPorts S start height level len).biUnion F ∪ realized.eventRunStationary C₀) := by
    have he : (parkedBandPorts S start height level len).biUnion F =
        (parkedBandPorts S start height level len).biUnion (fun p => (Fbox p).finsetCells) := by
      apply Finset.biUnion_congr rfl
      intro p hp
      have hp' : p ∈ S := (Finset.mem_filter.mp hp).1
      exact hFoot ⟨p,hp'⟩
    rwa [he]
  have hMargins (p : ι) (hp : p ∈ S) (hl : 0 < len p) (hs : start < level p) (ht : level p < top) :
      minimum ≤ f p 0 ∧ start + (minimum : ℤ) ≤ level p := by
    let t : slots := ⟨(p, false), mem_tags.mpr ⟨hp, hl, hs, ht⟩⟩
    let z := slotCut S level len start top t
    have h := (hCutPad z).1
    change start + ((max lower minimum : ℕ) : ℤ) ≤ level p at h
    have hMinPhysical : minimum ≤ physicalMinimum := by omega
    refine ⟨hMinPhysical.trans (hPhysicalWidths ⟨p, hp⟩ 0), ?_⟩
    have hm : (minimum : ℤ) ≤ ((max lower minimum : ℕ) : ℤ) := Int.ofNat_le.mpr (le_max_right lower minimum)
    omega
  have hRawDis : (I : Set ι).PairwiseDisjoint fun p => (original p).finsetCells :=
    fun p hp q hq hne => (hSeparated hp hq hne).disjoint_finsetCells (Int.natCast_nonneg physicalClearance)
  let nativeLabels := Fin ((banBound + Fintype.card slots + 1) * (8 * enlargement + 1) + Fintype.card slots)
  have hNativeApplication := solve (J := nativeLabels) ambient I original kind bottomGap topGap length gap countBound maxWidth oldExpansion oldA oldK
    S₀ realized C₀ hC₀ sub hSub hSubPos reverse physicalMinimum physicalClearance hGeom hRawDis hGlobal
    held clipIndex clips sideAll Lall stationaryBoxes stationaryActual clear collarMargin arrayGap stationaryGuard
  have applyNative := hNativeApplication hClearanceR hMax hStatCount hStation hClipPair hHistoryDis hHistory'
    hCarrierPair (fun p hp => (hCarrierFit p hp).1) hStat (fun p hp => (hCarrierFit p hp).2)
    hPer hMargins hHeight hClear hClearStation (Nat.zero_lt_of_lt hReserveAp |>.trans_le
      (hNodePad.trans (hPadT.trans (by omega))))
  have hFar' (v : V) (j : Fin 3) :
      (openCornerReach (f v.val) (L v) j : ℤ) + (travel : ℤ) + (nodeAperture : ℤ) + mesh +
        (if j = 2 then (outerDepth : ℤ) else 0) ≤
        openCornerAmbientHi (openCornerAnchor (Fbox v.val) (side v)) (side v) (G v) j := by
    have h : ((openCornerReach (f v.val) (L v) j + travel + nodeAperture + mesh +
        (if j = 2 then outerDepth else 0) : ℕ) : ℤ) ≤ _ := hFar v j
    by_cases hj : j = 2
    · simp only [if_pos hj, Nat.cast_add] at h ⊢
      exact h
    · simp only [if_neg hj, Nat.cast_add, Nat.cast_zero] at h ⊢
      exact h
  let cut (t : slots) := ((openCornerReach (f (own t).val) (L (own t)) (openCornerTurnAxis (axis S level len start top t)) +
    nodeAperture + wing : ℕ) : ℤ)
  let banned (j : Fin 3) := blockedCohortMeshLabels (Finset.univ : Finset V) (fun v => Fbox v.val) fineT j ∪
    (stationaryLeadBans (Finset.univ : Finset σ) statHalo long mesh j).image (wideNativeFineLabel enlargement)
  have hsWin (t : slots) (j : Fin 3) (hj : j ≠ 2) := (hCoarse t j hj)
  obtain ⟨C, N, hFit, hGrowN, hAtlas, finish⟩ :=
    applyNative G enlargement outerDepth nodeAperture slack landingDepth margin growth coarse
      banned (wing + nodeAperture) nodeAperture extra cut native hNodeAp hAT hNodePad
      (by omega) hAP (fun v j => ⟨(hRawWidth v j).1, (hL v j).2.1⟩)
      (fun t => (Nat.le_add_left _ _).trans (native t).native.span_min) hBend hWindowLocal
      (fun t j hj => ⟨(hsWin t j hj).1, (hsWin t j hj).2.1⟩) hInj
      (fun _ => Finset.subset_union_left) hRequiredMargin hRequiredChart hLandRec hLandMargin hMarginMesh
      (by
        intro v j _
        apply Int.ofNat_le.mpr
        have h := (hL v j).2.2.1
        have hL : L v j ≤ openCornerReach (f v.val) (L v) j := by fin_cases j <;> simp [openCornerReach]
        exact hMarginCollar.trans ((Nat.le_add_left _ _).trans (h.trans hL)))
      hNear hFar'
      (fun i j => (le_max_right _ _).trans (hPhysicalMin.trans (hPhysicalWidths (own i.val) j)))
      (fun i j => by
        simpa only [Nat.add_assoc] using
          (Nat.add_le_add_left (hCollarBudget j) _).trans (hL (own i.val) j).2.2.1)
      (fun i j => (le_max_left _ _).trans (hPhysicalMin.trans (hPhysicalWidths (own i.val) j)))
      hSlackCollar hSlackNative hGuardAp hGuardSlack (Nat.le_add_right _ _) hWallFat hWallFat hTurnCut hLandBudget
      hLateMargin (by
        have hM : 0 ≤ gridPitch mesh := by simp [gridPitch]
        change growth + ((chartFat : ℤ) + gridPitch mesh) ≤ (physicalClearance : ℤ) at hPhysInset
        omega) (fun v => (hFG v).1) (fun v => (hFG v).2) hCuts hAway hCopy hGrow
  let R (v : V) := (N v).box
  have hHalo (v : V) (j : Fin 3) :
      (paletteHalo (R v) (stationaryGuard + 1)).upper j -
        (paletteHalo (R v) (stationaryGuard + 1)).lower j ≤ (rawWidth : ℤ) := by
    have h := nativeReceiverHalo_width_bound (R v) (f v.val) (L v) maxWidth carrierMargin M travel nodeAperture mesh
      (fun j => (hRawWidth v j).2) (fun j => (hL v j).2.2.2.le) (hGrowN v) j
    dsimp only [paletteHalo, rawWidth] at h ⊢
    push_cast at h ⊢
    omega
  have hAwayLarge (v : V) (j : Fin 3) : if side v j then B.lower j + inset ≤ (G v).lower j
      else (G v).upper j + inset ≤ B.upper j := by
    have hm := (hGeom v.val (hMem v).1.1).boundary_gaps (movie.succAbove j)
    rw [(kind v.val).base_gap_of_not_run (hMem v).2 physicalMinimum physicalClearance j] at hm
    have hLow : (Fbox v.val).lower j = B.lower j ∨ (physicalClearance : ℤ) ≤ (Fbox v.val).lower j - B.lower j := hm.1
    have hHi : (Fbox v.val).upper j = B.upper j ∨ (physicalClearance : ℤ) ≤ B.upper j - (Fbox v.val).upper j := hm.2
    have hG : (Fbox v.val).IsNestedIn (G v) := (hFG v).1
    obtain ⟨hNL, _, hNU⟩ := hG j
    have hW : if side v j then B.lower j + (nodeAperture : ℤ) ≤ (G v).lower j
        else (G v).upper j + (nodeAperture : ℤ) ≤ B.upper j := hAway v j
    have hp := Int.ofNat_lt.mpr hAP
    have he : (Fbox v.val).lower j - (G v).lower j ≤ growth ∧
        (G v).upper j - (Fbox v.val).upper j ≤ growth := hGrow v j
    cases hs : side v j
    · simp only [hs, Bool.false_eq_true, if_false] at hW ⊢
      rcases hHi with hh | hh <;> omega
    · simp only [hs, if_true] at hW ⊢
      rcases hLow with hh | hh <;> omega
  have hOld (t : slots) (j : Fin 3) (hj : j ≠ 2) :
      B.lower j + inset ≤ (placedGridRoom mesh (coarse t)).lower j ∧
      (placedGridRoom mesh (coarse t)).upper j + inset ≤ B.upper j := by
    apply (native t).coarseRoom_tangentInset B (R (own t)) (G (own t)) (coarse t) enlargement nodeAperture
      (N (own t)).cut inset (axis_ne_vertical S level len start top t)
      (fun j => (hGeom (own t).val (hMem (own t)).1.1).nested (movie.succAbove j)) (N (own t)).nested
      (fun j hj => (hsWin t j hj).1) (hFit t) (fun j _ => hAwayLarge (own t) j) ?_ j hj
    intro k hk
    refine ⟨(hWindowLocal t k hk).1, ?_⟩
    have hLk : L (own t) k ≤ openCornerReach (f (own t).val) (L (own t)) k := by
      fin_cases k <;> simp [openCornerReach]
    have hf : (collarReserve : ℤ) ≤ openCornerReach (f (own t).val) (L (own t)) k :=
      Int.ofNat_le.mpr (((Nat.le_add_left _ _).trans (hL (own t) k).2.2.1).trans hLk)
    have hn := Int.natCast_nonneg nodeAperture
    change inset + (mesh : ℤ) ≤ (openCornerReach (f (own t).val) (L (own t)) k : ℤ) + nodeAperture
    omega
  have hRawPair : Pairwise (fun v w : V => (Fbox v.val).SeparatedBy (Fbox w.val) (physicalClearance : ℤ)) := by
    intro v w hne
    exact physicalMovieBandInventory_projected_separation I original movie sub physicalClearance hBand hSeparated
      ((mem_physicalMovieBandInventory I original movie sub v.val).mpr (hMem v).1)
      ((mem_physicalMovieBandInventory I original movie sub w.val).mpr (hMem w).1)
      (fun h => hne (Subtype.ext h))
  have hPairBig := nativeEnclosures_separated_of_raw_clearance (fun v : V => Fbox v.val) R G growth physicalClearance
    (2 * ((scale * M + packetGap : ℕ) : ℤ)) hRawPair (fun v => (N v).nested) hGrow hPhysPair
  have hGuardPair := nativeEnclosures_separated_of_raw_clearance (fun v : V => Fbox v.val) G G growth physicalClearance
    (max 1 (stationaryGuard : ℤ)) hRawPair (fun v j => ⟨le_rfl, ((hFG v).2 j).2.1, le_rfl⟩) hGrow hPhysGuard
  have hRS (v : V) (p : σ) : (R v).SeparatedBy (foreign p) 1 := by
    exact (hGS v p).mono_endpoints (fun j => ⟨((N v).nested j).1, ((N v).nested j).2.2⟩)
  have hCutStage (z : T) : start + (lower : ℤ) ≤ z.val ∧ z.val + (upper : ℤ) ≤ top := by
    obtain ⟨hl, hu⟩ := hCutPad z
    have hm : (lower : ℤ) ≤ ((max lower minimum : ℕ) : ℤ) := Int.ofNat_le.mpr (le_max_left lower minimum)
    exact ⟨by omega, hu⟩
  have hLateRoom : OrdinaryFarRoom B M reserve stationaryGuard mesh S Lall := by
    have hReserveMesh : reserve ≤ mesh := by omega
    have hFar : ((max reserve stationaryGuard : ℕ) : ℤ) ≤ (mesh : ℤ) :=
      Int.ofNat_le.mpr (max_le hReserveMesh hFarMesh)
    have hRadius : ((maxWidth + carrierMargin + (M : ℕ) : ℕ) : ℤ) ≤ (radius : ℤ) := by
      change ((maxWidth + carrierMargin + (M : ℕ) : ℕ) : ℤ) ≤
        ((2 * maxWidth + carrierMargin + (M : ℕ) + travel + nodeAperture + mesh + outerDepth +
          (nodeAperture + mesh) : ℕ) : ℤ)
      omega
    have hSpan (j : Fin 3) : 2 * ((radius : ℤ) + 2 * (mesh : ℤ)) + 1 ≤ B.upper j - B.lower j :=
      hAmbientGrowth _ (Fin.succAbove_ne _ _)
    refine ⟨?_, ?_, ?_⟩
    · intro j
      have hs := hSpan j
      omega
    · intro j
      have hs := hSpan j
      omega
    · intro p hp j
      let v : V := ⟨p, hp⟩
      have hLbound : (Lall p j : ℤ) < ((maxWidth + carrierMargin + (M : ℕ) : ℕ) : ℤ) := by
        have hl := (hL v j).2.2.2
        have hf := (hRawWidth v j).2
        change Lall p j < f p j + carrierMargin + (M : ℕ) at hl
        change f p j ≤ maxWidth at hf
        omega
      have hs := hSpan j
      omega
  obtain ⟨q, array, W, order, hPairLayout, hQSame, hLabels, hArrayFit,
    X, H, ports, inventory, streams, hCount, hACount, hWidth, hApart, hTo, hFrom,
    hOrigins, hProtect, hSource, hForeign, hForeignGap, hOwnGap, hCrossArray, hClearPhysical, hStage⟩ :=
    finish long minimumLead rawWidth stationaryWidth roomMargin compartment hMesh hHalo hStationWidth
      (fun t j hj => (hsWin t j hj).2.2) le_rfl hLeadMin hMinInset (fun t => hAwayLarge (own t) 2) hOld hComb hComp hCompWidth
      hCutStage hMeshFat hAmbient hSCut hStatIn hSP hSNonspan hGuardPair hSS hRS hPairBig hDepth hCoreWide
      (wideNativeGridScale_period enlargement hMT) hWidthR hFatR hCollarR hWindow hRegularMesh hArrayGap hPackWidth hShoulderMesh hLateRoom
      hActual hInterior
  let arrivalSide (t : slots) := side (own t) 2
  let localLayout := twoSidedCohortLayout S level len start top W order arrivalSide mesh hMesh
  let room (z : T) := (localLayout z).roomCore (localCohortOutputRoom order z)
  let arrays (z : T) := (X z).holdingBoundary
  have hRooms (z : T) : room z = placedGridCore mesh (array z) :=
    (twoSidedCohortLayout_outputRoom W order arrivalSide q array hLabels mesh hMesh z).2
  have hSMax : S.card ≤ maxPorts := (regularPhysicalMovieBandInventory_card_le I original movie kind sub).trans hMax
  have hCutsCount : nCuts ≤ 2 * maxPorts := (cohort_room_link_budgets S level len start top maxPorts hSMax).2.2.2
  obtain ⟨hKeys, hAtoms, hSupp⟩ := PhysicalCohortArrayPattern.emittedInventory_holding_readback _ room _ X inventory hTo hFrom
  have hArrayGapRead (t : Fin streams.count) : ∃ owner : Option T, ∀ z, ∀ p ∈ (arrays z).carriers,
      (streams.footprint t).SeparatedBy (arrayFootprint movie ((arrays z).atom p) scale)
        (ordinaryArrayPortGap owner z stationaryGuard mesh arrayGap) := by
    obtain ⟨owner, hOwner⟩ := hCrossArray t
    refine ⟨owner, fun z p hp => ?_⟩
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hp
    rw [(X z).holdingBoundary_atom j]
    exact hOwner z j
  refine ⟨room, arrays, ports, inventory, streams, hTop, hCutsCount, hCount, hACount, hKeys, ?_, ?_, ?_, ?_, ?_,
    hWidth, hApart, hProtect, fun z => (X z).holdingBoundary_chart_data, hForeign, hForeignGap, hOwnGap, hArrayGapRead, ?_, ?_⟩
  · simpa only [arrays, PhysicalCohortArrayPattern.holdingBoundary_footprintSupport] using hSupp
  · intro z p hp
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hp
    exact ⟨(hAtoms z j).trans ((X z).holdingBoundary_atom j).symm, rfl⟩
  · intro z
    refine ⟨?_, by simpa only [arrays, PhysicalCohortArrayPattern.holdingBoundary_footprintSupport] using (X z).region_subset_room⟩
    rw [hRooms z]
    intro j
    have h : (compartment z).lower j + (roomMargin : ℤ) ≤ (placedGridRoom mesh (array z)).lower j ∧
        (placedGridRoom mesh (array z)).upper j + (roomMargin : ℤ) ≤ (compartment z).upper j := hArrayFit z j
    have hm := Int.natCast_nonneg mesh
    have hr := Int.natCast_nonneg roomMargin
    simp only [placedGridRoom, placedGridCore] at h ⊢
    omega
  · intro z j
    rw [hRooms z]
    exact ⟨by simp only [placedGridCore]; ring, placedGridCore_meshEndpoints mesh (array z) j⟩
  · simpa only [hRooms] using twoSidedCohortArrayRooms_separated W order q array hLabels mesh hMesh hPairLayout
  · cases hReverse : reverse
    · simpa only [hReverse, Bool.false_eq_true, if_false] using hClearPhysical
    · have h := hClearPhysical
      simp only [hReverse, if_true] at h ⊢
      change Disjoint ports (reflectRegion movie center physical) at h
      simpa only [reflectRegion_involutive] using reflectRegion_disjoint movie center h
  · cases hReverse : reverse
    · simpa only [hReverse, Bool.false_eq_true, if_false] using hStage
    · have hh := hStage
      simp only [hReverse, if_true] at hh ⊢
      refine ⟨hh.2.2.2.1, hh.2.2.2.2.1, hh.2.2.2.2.2.1, ?_, ?_, ?_, ?_, hh.2.2.2.2.2.2.2⟩
      · intro t p
        change Disjoint (projectedLatticeBox ((streams.box t).reflect movie center) movie).finsetCells
          (stationaryBoxes p).finsetCells
        rw [projectedLatticeBox_reflect_movie]
        exact hForeign t p
      · intro t p
        change (projectedLatticeBox ((streams.box t).reflect movie center) movie).SeparatedBy
          (stationaryBoxes p) (stationaryGuard : ℤ)
        rw [projectedLatticeBox_reflect_movie]
        exact hForeignGap t p
      · intro t p hp
        change (projectedLatticeBox ((streams.box t).reflect movie center) movie).SeparatedBy
          (Fbox p) (stationaryGuard : ℤ)
        rw [projectedLatticeBox_reflect_movie]
        exact hOwnGap t p hp
      · intro t
        change ∃ owner : Option T, ∀ z, ∀ p ∈ (arrays z).carriers,
          (projectedLatticeBox ((streams.box t).reflect movie center) movie).SeparatedBy
            (arrayFootprint movie ((arrays z).atom p) scale) (ordinaryArrayPortGap owner z stationaryGuard mesh arrayGap)
        simp only [projectedLatticeBox_reflect_movie]
        exact hArrayGapRead t

/-- The same event certificate with the original parameter order. -/
theorem exists_uniformShoulderedScheduledOrdinaryWallEvent_four {P : Finset (Box 4)}
    (hP : TwoAxisCondition P) (movie : Fin 4) : scheduledWallStatement P movie false := by
  classical
  obtain ⟨Dq, hDq, solve⟩ := exists_uniformShoulderedScheduledOrdinaryWallEvent_sourceCountsFirst_four hP movie
  refine ⟨Dq, hDq, fun M hM hDM floor => ?_⟩
  obtain ⟨width, hWide, hFloor, solve⟩ := solve M hM hDM floor
  refine ⟨width, hWide, hFloor, fun guard hg => ?_⟩
  obtain ⟨qMinimum, hQM, minimum, lower, upper, ordinaryTime, ordinaryTransverse, aperture, sourceRadius, collarCutoff, need,
    hMin, hLo, hUp, hOrd, hTransverse, hAperture, hRadius, hTransWidth, hNeed, hNeedEq,
    c, d, period, hCD, hc, hd, hMP, hPeriod, solve⟩ := solve guard hg
  refine ⟨qMinimum, hQM, minimum, lower, upper, ordinaryTime, ordinaryTransverse, aperture, sourceRadius, collarCutoff, need,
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
