import Theorems.RectangleTilingsOrdinaryScalarCompiler
import Theorems.RectangleTilingsInwardOrdinaryBirth
import Theorems.RectangleTilingsBackwardEventUnaryParkingJoin
import Theorems.RectangleTilingsScheduledPortArrayClearance
import Theorems.RectangleTilingsOrdinaryBirthAtlas

/-! The checked ordinary birth and its actual inward source family. -/
set_option autoImplicit false
set_option maxHeartbeats 16000000
set_option maxRecDepth 18500
noncomputable section

namespace ContinuousRectangleTilings.LiteralCohortTags

open ProjectedArray RectilinearNetworkSkeleton
open scoped Classical

structure ActualOrdinaryBirth {σ ι : Type}
    (P : Finset (Box 4)) (M : ℕ+) (movie : Fin 4) (B : HalfOpenLatticeBox 3)
    (V : EventInterval) (reverse : Bool) {events : ℕ}
    (compartments : MovieEndpointTag M events → HalfOpenLatticeBox 3) (event : Fin events)
    (mesh scale arrayGap width sourceBound arrayBound maxCuts reserve stationGuard : ℕ) (guard : ℤ)
    (physical : Finset (Site 4)) (stationary : Finset (Site 3)) (boxes : σ → HalfOpenLatticeBox 3)
    (exitKeys : Finset ι) (exitBoxes : ι → HalfOpenLatticeBox 3) where
  born : ArrayBoundary P movie scale
  catalogue : CausalHoldingRoomCatalogue compartments mesh arrayGap born
  cut : catalogue.Slot → ℤ
  cut_count : Fintype.card catalogue.Slot ≤ maxCuts
  local_count : ∀ z, (catalogue.template z).carriers.card ≤ arrayBound
  owner : ∀ z, catalogue.owner z = scheduledEventEndpointTag M event reverse V.lower V.width (cut z)
  height_at_cut : ∀ z p, p ∈ (catalogue.template z).carriers → born.height p = (cut z - V.lower).toNat
  strict : ∀ p ∈ born.carriers, born.height p < V.width
  ports : Finset (Site 4)
  portsDisjointPhysical : Disjoint ports physical
  sources : LiteralMoviePorts M movie (if reverse then V.lower else V.upper) (width + M) sourceBound (!reverse) ports
  sourceWidth : ∀ p j, j ≠ sources.normal p → (width : ℤ) ≤ (sources.box p).upper j - (sources.box p).lower j
  sourceWall : ∀ p, EventStreamProtection B movie (sources.box p) (sources.normal p) reserve guard
  sourceFar : ∀ p, EventStreamFarMargin B movie (sources.box p) (sources.normal p) stationGuard
  sourcePair : Pairwise fun p q => (sources.footprint p).SeparatedBy (sources.footprint q) guard
  sourceStation : ∀ p q, (sources.footprint p).SeparatedBy (boxes q) (stationGuard : ℤ)
  sourceExit : ∀ p q, q ∈ exitKeys → (sources.footprint p).SeparatedBy (exitBoxes q) (stationGuard : ℤ)
  sourceBorn : ∀ p q, q ∈ born.carriers →
    (sources.footprint p).SeparatedBy (arrayFootprint movie (born.atom q) scale) (stationGuard : ℤ)
  positive :
    let W := V.movieOriented (!reverse)
    let U := if reverse then reflectRegion movie 0 physical else physical
    let reserve := (U ∩ extrudedRegion movie W.lower W.width B.finsetCells) ∪
      extrudedRegion movie W.lower W.width stationary
    let emitted := Finset.univ.biUnion fun p => (sources.orientedParkingClip p).movieCells
    PositiveArrayStage B.finsetCells (ArrayBoundary.empty P movie scale) born (reserve ∪ emitted) W.lower W.width

namespace ActualOrdinaryBirth

theorem orientedSources_disjoint_physical {σ ι : Type} {P : Finset (Box 4)} {M : ℕ+} {movie : Fin 4}
    {B : HalfOpenLatticeBox 3} {V : EventInterval} {reverse : Bool} {events : ℕ}
    {compartments : MovieEndpointTag M events → HalfOpenLatticeBox 3} {event : Fin events}
    {mesh scale arrayGap width sourceBound arrayBound maxCuts reserve stationGuard : ℕ} {guard : ℤ}
    {physical : Finset (Site 4)} {stationary : Finset (Site 3)} {boxes : σ → HalfOpenLatticeBox 3}
    {exitKeys : Finset ι} {exitBoxes : ι → HalfOpenLatticeBox 3}
    (R : ActualOrdinaryBirth P M movie B V reverse compartments event mesh scale arrayGap width sourceBound
      arrayBound maxCuts reserve stationGuard guard physical stationary boxes exitKeys exitBoxes) :
    Disjoint (Finset.univ.biUnion fun p => (R.sources.orientedParkingClip p).movieCells)
      (if reverse then reflectRegion movie 0 physical else physical) := by
  rw [R.sources.orientedParkingClip_familyCover]
  cases reverse
  · exact R.portsDisjointPhysical
  · exact reflectRegion_disjoint movie 0 R.portsDisjointPhysical

theorem orientedSource_farMargin {σ ι : Type} {P : Finset (Box 4)} {M : ℕ+} {movie : Fin 4}
    {B : HalfOpenLatticeBox 3} {V : EventInterval} {reverse : Bool} {events : ℕ}
    {compartments : MovieEndpointTag M events → HalfOpenLatticeBox 3} {event : Fin events}
    {mesh scale arrayGap width sourceBound arrayBound maxCuts reserve stationGuard : ℕ} {guard : ℤ}
    {physical : Finset (Site 4)} {stationary : Finset (Site 3)} {boxes : σ → HalfOpenLatticeBox 3}
    {exitKeys : Finset ι} {exitBoxes : ι → HalfOpenLatticeBox 3}
    (R : ActualOrdinaryBirth P M movie B V reverse compartments event mesh scale arrayGap width sourceBound
      arrayBound maxCuts reserve stationGuard guard physical stationary boxes exitKeys exitBoxes)
    (p : Fin R.sources.count) :
    let C := R.sources.orientedParkingClip p
    (stationGuard : ℤ) ≤ C.footprint.lower C.normal - B.lower C.normal ∨
      (stationGuard : ℤ) ≤ B.upper C.normal - C.footprint.upper C.normal := by
  intro C
  have hAxis : movie.succAbove C.normal = R.sources.normal p := R.sources.clipNormal_eq p
  change (stationGuard : ℤ) ≤ (R.sources.box p).lower (movie.succAbove C.normal) - B.lower C.normal ∨
    (stationGuard : ℤ) ≤ B.upper C.normal - (R.sources.box p).upper (movie.succAbove C.normal)
  rw [hAxis]
  exact R.sourceFar p C.normal hAxis

def sources_castFace {M : ℕ+} {movie : Fin 4} {x y : ℤ} {width bound : ℕ} {forward : Bool}
    {U : Finset (Site 4)} (T : LiteralMoviePorts M movie x width bound forward U) (h : x = y) :
    LiteralMoviePorts M movie y width bound forward U :=
  { T with on_face := fun p => (T.on_face p).trans h }

end ActualOrdinaryBirth

namespace OrdinaryLateScalars
theorem compile_inwardBirth_inSharedRooms_four
    {P : Finset (Box 4)} {movie : Fin 4} {M : ℕ+} {E : OrdinaryScalarInputs M}
    {qFat qClear requestedArrayGap stationaryMinimum stationaryGuard : ℕ}
    (L : OrdinaryLateScalars E qFat qClear requestedArrayGap stationaryMinimum stationaryGuard)
    (phase : OrdinarySourcePhase M) (width bound stationaryBound : ℕ)
    (compile : ShoulderedScheduledEventAtScalars P movie M width E.minimum phase.lower phase.upper E.aperture E.guard
      E.sourceRadius E.collarCutoff E.need E.period E.reserve E.scale E.nativeK E.nativeFat E.periodicFat
      E.receiverK E.receiverAperture E.pad E.fineT E.maxPorts stationaryBound E.arrayBound E.regularFat
      E.regularClear L.packetGap L.receiverDepth L.chartFat E.nativeGap E.nativeDepth bound) :
      ∀ {ι σ κ ζ : Type} [DecidableEq ι] [Fintype σ]
        (ambient : HalfOpenLatticeBox 4) (I : Finset ι) (original : ι → HalfOpenLatticeBox 4)
        (kind : ι → DirectionalHoleKind movie)
        (bottomGap topGap length gap countBound maxWidth oldExpansion oldA oldK : ℕ)
        (S₀ : ScheduledDirectionalMovie P ambient I original movie M kind bottomGap topGap length gap countBound
          maxWidth oldExpansion oldA oldK)
        (realized : ScheduledMovieRealization S₀)
        (C₀ : Finset (PhysicalMovieEvent ι)) (_hC₀ : C₀ ∈ S₀.ordered)
        (sub : EventInterval) (_hSub : (S₀.band C₀).lower ≤ sub.lower ∧ sub.upper ≤ (S₀.band C₀).upper)
        (_hSubPos : sub.lower < sub.upper) (reverse : Bool)
        (bandWidth physicalClearance : ℕ)
        (_hGeom : ∀ i ∈ I, DirectionalHoleAdmissible ambient (original i) movie M E.physicalMinimum
          maxWidth physicalClearance (kind i))
        (_hSeparated : (I : Set ι).Pairwise fun p q => (original p).SeparatedBy (original q) (physicalClearance : ℤ))
        (_hGlobal : finiteRegionCharge P (ambient.finsetCells \ realized.rawPhysical) = 0)
        (held : ArrayBoundary P movie E.scale) (clipIndex : Finset κ) (clips : κ → PeriodicMovieClip M movie)
        (stationaryBoxes : σ → HalfOpenLatticeBox 3) (stationaryActual : σ → Finset (Site 3))
        (long : σ → Fin 3) (stationaryWidth roomMargin : ℕ)
        {events side gWidth gDepth gMargin outerMargin gGuard : ℕ}
        (J : Finset ζ) (obs : ζ → HalfOpenLatticeBox 3)
        (grid : SharedMovieEndpointGrid M events (projectedLatticeBox ambient movie) J obs
          side gWidth gDepth gMargin outerMargin gGuard)
        (event : Fin events),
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
      let physical := (realized.wrappedPhysical ∩ extrudedRegion movie start height B.finsetCells) ∪
        extrudedRegion movie start height (held.footprintSupport ∪ lanes)
      I.card ≤ E.maxPorts → Fintype.card σ ≤ stationaryBound →
      stationary = realized.eventRunStationary C₀ ∪ (held.footprintSupport ∪ lanes) →
      (clipIndex : Set κ).PairwiseDisjoint (fun p => (clips p).footprint.finsetCells) →
      Disjoint held.footprintSupport lanes →
      held.footprintSupport ∪ lanes ⊆ B.finsetCells \
        ((parkedBandPorts S start height level len).biUnion (fun p => (Fbox p).finsetCells) ∪ realized.eventRunStationary C₀) →
      (M : ℕ) ∣ height →
      let scale := E.scale
      let reserve := E.reserve
      let guard := E.guard
      let arrayGap := L.arrayGap
      let mesh := L.mesh
      let statHalo (p : σ) := paletteHalo (B.clippedGuard (stationaryBoxes p) stationaryGuard) 1
      let compartment (z : T) := grid.room (scheduledEventEndpointTag M event reverse start height z.val)
      sub.upper - sub.lower ≤ (bandWidth : ℤ) →
      L.physicalClearanceFloor maxWidth stationaryWidth stationaryBound bandWidth ≤ physicalClearance →
      (∀ j, (L.ambientWidthFloor maxWidth stationaryWidth stationaryBound : ℤ) ≤ B.upper j - B.lower j) →
      L.inset ≤ (outerMargin : ℤ) → L.roomWidth maxWidth stationaryWidth stationaryBound roomMargin ≤ side →
      (∀ p, stationaryActual p ⊆ (stationaryBoxes p).finsetCells) →
      (∀ p, (stationaryBoxes p).IsNestedIn B) →
      (∀ v : V, ∀ p, (Fbox v.val).SeparatedBy (stationaryBoxes p) (L.physicalNativeGap maxWidth stationaryWidth stationaryBound : ℤ)) →
      (∀ p j, j ≠ long p → (statHalo p).upper j - (statHalo p).lower j ≤ (stationaryWidth : ℤ)) →
      (∀ z : T, start + (max phase.lower E.minimum : ℕ) ≤ z.val ∧ z.val + (phase.upper : ℤ) ≤ top) →
      StationaryAtlasCuts B 0 mesh L.chartFat stationaryBoxes →
      (∀ p j, (stationaryBoxes p).lower j < (stationaryBoxes p).upper j) →
      (∀ p, ProjectedRodExterior.NonspanningTwo B (stationaryBoxes p)) →
      (Pairwise fun p r => (stationaryBoxes p).SeparatedBy (stationaryBoxes r) 1) →
      (∀ p, FiniteRegionTiling (deleteAxisPalette P movie) ((stationaryBoxes p).finsetCells \ stationaryActual p)) →
      Nonempty (ActualOrdinaryBirth P M movie B sub reverse grid.room event mesh scale arrayGap width
        (4 * E.maxPorts * max (2 * bound) 2) E.arrayBound (2 * E.maxPorts) reserve stationaryGuard guard
        realized.wrappedPhysical (held.footprintSupport ∪ lanes) stationaryBoxes
        (parkedBandPorts S start height level len) Fbox) := by
  intro ι σ κ ζ _ _ ambient I original kind bottomGap topGap length gap countBound maxWidth oldExpansion oldA oldK
    schedule realized C₀ hC₀ sub hSub hSubPos reverse bandWidth physicalClearance hGeom hSeparated hGlobal
    held clipIndex clips stationaryBoxes stationaryActual long stationaryWidth roomMargin
    events side gWidth gDepth gMargin outerMargin gGuard J obs grid event
    S V B start height top center len level Fbox lanes stationary T D physical
    hMax hCount hRegistry hClipPair hHeldPair hHeldInside hPeriod
    scale reserve guard arrayGap mesh statHalo compartment
    hBand hClear hAmbient hGridInset hGridWidth hActual hStationIn hNative hStationWidth
    hCut hCuts hPositive hNonspan hStationPair hInterior
  obtain ⟨room, arrays, ports, inventory, streams, hTop, hCutCount, hSourceCount, hArrayCount, hKeys, hFoots,
      hAtoms, hRooms, hGrid, hApart, hWidths, hPairs, hWall, hArrays, hStationDisj, hStation, hExit, hArrayGuard,
      hPhysicalPorts, hStage⟩ :=
    L.compile_inSharedRooms_four phase width bound stationaryBound compile ambient I original kind bottomGap topGap
      length gap countBound maxWidth oldExpansion oldA oldK schedule realized C₀ hC₀ sub hSub hSubPos reverse
      bandWidth physicalClearance hGeom hSeparated hGlobal held clipIndex clips stationaryBoxes stationaryActual long
      stationaryWidth roomMargin J obs grid event hMax hCount hRegistry hClipPair hHeldPair hHeldInside hPeriod
      hBand hClear hAmbient hGridInset hGridWidth hActual hStationIn hNative hStationWidth
      hCut hCuts hPositive hNonspan hStationPair hInterior
  have hTop' : top = sub.upper := hTop
  have hMeshPos : 0 < mesh := M.pos.trans_le ((Nat.le_add_left _ _).trans L.hMeshWall)
  let catalogue : CausalHoldingRoomCatalogue grid.room mesh arrayGap inventory := {
    Slot := T
    finiteSlots := inferInstance
    room := room
    template := arrays
    owner := fun z => scheduledEventEndpointTag M event reverse start height z.val
    covers := hKeys
    nested := fun z => (hRooms z).1
    width := fun z j => (hGrid z j).1
    grid := fun z j => (hGrid z j).2
    apart := fun _ _ h => (hApart h).lower_gap (Int.ofNat_le.mpr hMeshPos)
    clear := fun z => (hArrays z).2.1
    arrayApart := fun z => (hArrays z).2.2 }
  have hStrict (p : ArrayCarrier P) (hp : p ∈ inventory.carriers) : inventory.height p < sub.width := by
    obtain ⟨z, _, hz⟩ := Finset.mem_biUnion.mp (hKeys ▸ hp)
    have hRead : inventory.height p = (z.val - sub.lower).toNat :=
      (congrArg Atom.height (hAtoms z p hz).1).trans (hAtoms z p hz).2
    rw [hRead]
    have hLo := (hCut z).1
    have hHi := (hCut z).2
    have hWidth := sub.width_cast
    have hUp := Int.ofNat_lt.mpr phase.hUpper
    change sub.lower + (max phase.lower E.minimum : ℕ) ≤ z.val at hLo
    have hHi' : z.val + (phase.upper : ℤ) ≤ sub.upper := hHi.trans hTop'.le
    omega
  have hGap : stationaryGuard ≤ mesh + arrayGap := L.hMeshGuard.trans (Nat.le_add_right _ _)
  have hInventoryAtoms (z : T) (p : ArrayCarrier P) (hp : p ∈ (arrays z).carriers) :
      inventory.atom p = (arrays z).atom p := (hAtoms z p hp).1
  cases hReverse : reverse
  · have hBirth := hStage
    simp only [hReverse, Bool.false_eq_true, if_false] at hBirth
    have hPhysicalPorts' := hPhysicalPorts
    simp only [hReverse, Bool.false_eq_true, if_false] at hPhysicalPorts'
    have hDisj : Disjoint ports realized.wrappedPhysical := by
      apply Finset.disjoint_left.mpr
      intro u hu hRaw
      have hWithin := hBirth.reserveSubset (Finset.mem_union_right _ hu)
      exact Finset.disjoint_left.mp hPhysicalPorts' hu
        (Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hRaw, hWithin⟩))
    let sources : LiteralMoviePorts M movie sub.upper (width + M) (4 * E.maxPorts * max (2 * bound) 2) true ports :=
      { ActualOrdinaryBirth.sources_castFace streams hTop with count_le := hSourceCount }
    refine ⟨{
      born := inventory
      catalogue := catalogue
      cut := Subtype.val
      cut_count := hCutCount
      local_count := fun z => (hArrays z).1
      owner := fun _ => by simp only [catalogue, hReverse]; rfl
      height_at_cut := fun z p hp => (congrArg Atom.height (hAtoms z p hp).1).trans (hAtoms z p hp).2
      strict := hStrict
      ports := ports
      portsDisjointPhysical := hDisj
      sources := sources
      sourceWidth := hWidths
      sourceWall := fun p => (hWall p).1
      sourceFar := fun p => (hWall p).2.lower_bound (le_max_right _ _)
      sourcePair := hPairs
      sourceStation := hStation
      sourceExit := hExit
      sourceBorn := fun p => scheduledPort_clears_mergedArrayInventory (streams.footprint p) inventory arrays
        hKeys hInventoryAtoms hGap (hArrayGuard p)
      positive := ?_ }⟩
    have hFamily := sources.orientedParkingClip_familyCover
    simp only [if_true] at hFamily
    simp only [Bool.not_false, EventInterval.movieOriented, if_true, Bool.false_eq_true, if_false]
    change PositiveArrayStage B.finsetCells (ArrayBoundary.empty P movie scale) inventory
      (physical ∪ Finset.univ.biUnion (fun p : Fin sources.count => (sources.orientedParkingClip p).movieCells)) start height
    rw [hFamily]
    exact hBirth
  · have hBackward := hStage
    simp only [hReverse, if_true] at hBackward
    obtain ⟨hBW, hBP, hBWall, _, hBStation, hBExit, hBGuard, hBirth⟩ := hBackward
    have hPhysicalPorts' := hPhysicalPorts
    simp only [hReverse, if_true] at hPhysicalPorts'
    have hDisj : Disjoint (reflectRegion movie center ports) realized.wrappedPhysical := by
      apply Finset.disjoint_left.mpr
      intro u hu hRaw
      have hWithin := hBirth.reserveSubset (Finset.mem_union_right _ hu)
      exact Finset.disjoint_left.mp hPhysicalPorts' hu
        (Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hRaw, hWithin⟩))
    have hFace : center - top = sub.lower := by rw [hTop']; dsimp only [center]; omega
    let R := streams.reflect center
    let sources : LiteralMoviePorts M movie sub.lower (width + M) (4 * E.maxPorts * max (2 * bound) 2) false
        (reflectRegion movie center ports) :=
      { ActualOrdinaryBirth.sources_castFace R hFace with count_le := hSourceCount }
    refine ⟨{
      born := inventory
      catalogue := catalogue
      cut := Subtype.val
      cut_count := hCutCount
      local_count := fun z => (hArrays z).1
      owner := fun _ => by simp only [catalogue, hReverse]; rfl
      height_at_cut := fun z p hp => (congrArg Atom.height (hAtoms z p hp).1).trans (hAtoms z p hp).2
      strict := hStrict
      ports := reflectRegion movie center ports
      portsDisjointPhysical := hDisj
      sources := sources
      sourceWidth := hBW
      sourceWall := fun p => (hBWall p).1
      sourceFar := fun p => (hBWall p).2.lower_bound (le_max_right _ _)
      sourcePair := hBP
      sourceStation := hBStation
      sourceExit := by
        intro p q hq
        exact hBExit p q (by simpa only [level, hReverse, if_true] using hq)
      sourceBorn := fun p => scheduledPort_clears_mergedArrayInventory (R.footprint p) inventory arrays
        hKeys hInventoryAtoms hGap (hBGuard p)
      positive := ?_ }⟩
    have hFamily := sources.orientedParkingClip_familyCover
    simp only [Bool.false_eq_true, if_false] at hFamily
    simp only [Bool.not_true, if_true]
    let inward := sub.movieOriented false
    change PositiveArrayStage B.finsetCells (ArrayBoundary.empty P movie scale) inventory
      (((reflectRegion movie 0 realized.wrappedPhysical ∩ extrudedRegion movie inward.lower inward.width B.finsetCells) ∪
        extrudedRegion movie inward.lower inward.width (held.footprintSupport ∪ lanes)) ∪
          Finset.univ.biUnion (fun p : Fin sources.count => (sources.orientedParkingClip p).movieCells))
        inward.lower inward.width
    rw [hFamily]
    exact PositiveArrayStage.inward_of_backward_birth sub realized.wrappedPhysical (reflectRegion movie center ports)
      (held.footprintSupport ∪ lanes) inventory (fun p hp => (hStrict p hp).le) hBirth

end OrdinaryLateScalars

end ContinuousRectangleTilings.LiteralCohortTags
