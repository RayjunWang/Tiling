import Theorems.RectangleTilingsSelectInwardOrdinaryParking
import Theorems.RectangleTilingsActualOrdinaryBirthPlacement
import Theorems.RectangleTilingsOwnedOrdinaryHistoryStock

/-! Join the actual ordinary compiler's emitted arrays and outlets to
the literal event cell. The next cell sees exactly the newly born and
previously held stock, with the unchanged physical bank proof. -/
set_option autoImplicit false
set_option maxHeartbeats 12500000
set_option maxRecDepth 16000
noncomputable section

namespace ContinuousRectangleTilings.LiteralCohortTags.ActualOrdinaryBirth

open ProjectedArray OutsideCellBatch
open scoped Classical

variable {σ ι τ κ : Type} {P : Finset (Box 4)} {M bankMesh : ℕ+} {movie : Fin 4} {A : HalfOpenLatticeBox 3}
  {phase : Site 3} {keys : Finset τ} {J : Finset κ} {obs : κ → HalfOpenLatticeBox 3}
  {side bankGap margin ports : ℕ} (L : PreselectedTransverseLanes bankMesh phase A keys J obs side bankGap margin)
  {lo hi : ℤ} {C : LiteralMovieChronology lo hi M} (address : Fin C.count × Fin ports ↪ τ) (k : Fin C.count)
  {events mesh scale arrayGap slotsPerBirth arraysPerSlot width sourceBound arrayBound maxCuts reserve stationGuard : ℕ}
  {guard : ℤ} {reverse : Bool} {V park : EventInterval}
  {compartments : MovieEndpointTag M events → HalfOpenLatticeBox 3} {event : Fin events}
  {orig physical : Finset (Site 4)} {stationary native prior static released : Finset (Site 3)}
  {boxes : σ → HalfOpenLatticeBox 3} {exitKeys : Finset ι} {exitBoxes : ι → HalfOpenLatticeBox 3}
  (F : ActualOrdinaryBirth P M movie A V reverse compartments event mesh scale arrayGap width sourceBound arrayBound
    maxCuts reserve stationGuard guard orig stationary boxes exitKeys exitBoxes)
  {cap held : ArrayBoundary P movie scale} {entryIndex : ℕ}
  (H : CausalOrdinaryArrayState compartments reverse mesh arrayGap slotsPerBirth arraysPerSlot cap entryIndex held)

include H in
theorem compile_owned_cell_and_state
    {terminal slotNeed inset runBound common : ℕ} {runRegion : Finset (Site 4)}
    (hUpper : width + (M : ℕ) ≤ common)
    (run : LiteralMoviePorts M movie (if reverse then V.lower else V.upper) common runBound (!reverse) runRegion)
    (hDis : Disjoint F.ports runRegion) (hPorts : ((F.sources.weakenBounds hUpper (le_refl sourceBound)).append run hDis).count ≤ ports)
    (clock : InwardOrdinaryCellShape (movie := movie) C k A.finsetCells
      (V.movieOriented (!reverse)) park physical native released)
    (hEvent : event.val = entryIndex) (hCuts : maxCuts ≤ slotsPerBirth) (hLocal : arrayBound ≤ arraysPerSlot)
    (hP : TwoAxisCondition P) (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ))
    (hTerminal : 0 < terminal) (hScale : 0 < scale)
    (hRoom : Pairwise fun a b => (compartments a).SeparatedBy (compartments b) 1)
    (hPrior : prior ⊆ A.finsetCells) (hRelease : released ⊆ A.finsetCells \ (native ∪ prior))
    (hReleasedPositive : FiniteRegionTiling (deleteAxisPalette P movie) released)
    (hHeld : held.footprintSupport ⊆ A.finsetCells)
    (stock : PeriodicMovieClip M movie → Prop)
    (hStock : ∀ p, stock (((F.sources.weakenBounds hUpper (le_refl sourceBound)).append run hDis).orientedParkingClip p))
    (hExteriorOwner : Disjoint (if !reverse then F.ports else reflectRegion movie 0 F.ports) physical)
    (hExteriorApart : ∀ p : Fin F.sources.count, Disjoint (F.sources.orientedParkingClip p).footprint.finsetCells
      ((native ∪ prior) ∪ released))
    (hRunCells : ∀ p : Fin run.count, (run.orientedParkingClip p).movieCells ⊆ physical)
    (hRunFoot : ∀ p : Fin run.count, (run.orientedParkingClip p).footprint.finsetCells ⊆ released)
    (hRunStart : ∀ p : Fin run.count, (V.movieOriented (!reverse)).lower ≤ (run.orientedParkingClip p).start)
    (hPair : Pairwise fun p q : Fin ((F.sources.weakenBounds hUpper (le_refl sourceBound)).append run hDis).count =>
      Disjoint (((F.sources.weakenBounds hUpper (le_refl sourceBound)).append run hDis).orientedParkingClip p).footprint.finsetCells
        (((F.sources.weakenBounds hUpper (le_refl sourceBound)).append run hDis).orientedParkingClip q).footprint.finsetCells)
    (hClipNative : ∀ p : Fin ((F.sources.weakenBounds hUpper (le_refl sourceBound)).append run hDis).count,
      Disjoint (((F.sources.weakenBounds hUpper (le_refl sourceBound)).append run hDis).orientedParkingClip p).footprint.finsetCells native)
    (hClipBank : ∀ p : Fin ((F.sources.weakenBounds hUpper (le_refl sourceBound)).append run hDis).count, ∀ q ∈ keys, ∀ n,
      Disjoint (L.box (q, n)).finsetCells (((F.sources.weakenBounds hUpper (le_refl sourceBound)).append run hDis).orientedParkingClip p).footprint.finsetCells)
    (select : 0 < ((F.sources.weakenBounds hUpper (le_refl sourceBound)).append run hDis).count →
      Nonempty (InwardOrdinaryParkingSelection (P := P) L address k ((F.sources.weakenBounds hUpper (le_refl sourceBound)).append run hDis) hPorts
        (prior := prior) (terminal := terminal) (slotNeed := slotNeed) (inset := inset) clock F.born held)) :
    let birth := V.movieOriented (!reverse)
    let slab := extrudedRegion movie birth.lower birth.width A.finsetCells
    let old := extrudedRegion movie birth.lower birth.width held.footprintSupport
    let source := if !reverse then F.ports else reflectRegion movie 0 F.ports
    let mask := ((physical ∩ slab) ∪ extrudedRegion movie birth.lower birth.width prior) ∪ source
    stationary = (held.footprintSupport ∪ prior) ∪ static →
    physical ∩ slab = ((if reverse then reflectRegion movie 0 orig else orig) ∩ slab) ∪
      extrudedRegion movie birth.lower birth.width static →
    Disjoint mask old →
    ∃ batch : OutsideCellBatch C movie A.finsetCells k, ∃ next : ArrayBoundary P movie scale,
      batch.StrictAtRight ∧
      Nonempty (OwnedBankCell (P := P) L address stock terminal inset physical
        (if !reverse then runRegion else reflectRegion movie 0 runRegion) batch) ∧
      Nonempty (CausalOrdinaryArrayState compartments reverse mesh arrayGap slotsPerBirth arraysPerSlot cap (entryIndex + 1) next) ∧
      CellPositive physical prior batch held next := by
  intro birth slab old source mask hStation hPhys hClear
  have hSource : Finset.univ.biUnion (fun p => (F.sources.orientedParkingClip p).movieCells) = source :=
    F.sources.orientedParkingClip_cover
  have hMask : (((if reverse then reflectRegion movie 0 orig else orig) ∩ slab) ∪
      extrudedRegion movie birth.lower birth.width stationary) ∪
      Finset.univ.biUnion (fun p => (F.sources.orientedParkingClip p).movieCells) = mask ∪ old := by
    rw [hSource, hStation, extrudedRegion_union_sets, extrudedRegion_union_sets]
    change _ = (((physical ∩ slab) ∪ extrudedRegion movie birth.lower birth.width prior) ∪ source) ∪
      extrudedRegion movie birth.lower birth.width held.footprintSupport
    rw [hPhys]
    ac_rfl
  have hBirth : PositiveArrayStage A.finsetCells (ArrayBoundary.empty P movie scale) F.born
      (mask ∪ old) birth.lower birth.width := hMask ▸ F.positive
  have hExterior : source ⊆ slab := by
    intro u hu
    exact hBirth.reserveSubset (Finset.mem_union_left _ (Finset.mem_union_right _ hu))
  have hStrict : ∀ p ∈ F.born.carriers, F.born.height p < birth.width := by
    simpa only [birth, EventInterval.movieOriented_width] using F.strict
  obtain ⟨batch, next, hStrictRight, hBank, hKeys, hOld, hNew, hLocalPositive⟩ :=
    clock.compile_ownedCell L address (F.sources.weakenBounds hUpper (le_refl sourceBound)) run hDis hPorts hP hM hTerminal hScale hPrior hRelease hReleasedPositive
      held F.born hHeld hStrict stock hStock hExterior hExteriorOwner hExteriorApart hRunCells hRunFoot hRunStart hPair
      hClipNative hClipBank select hClear hBirth
  have hOrigin (z : F.catalogue.Slot) : (F.catalogue.owner z).1 = some event := by
    rw [F.owner]
    rfl
  have hPeriod : (M : ℕ) ∣ V.width := by
    simpa only [EventInterval.movieOriented_width] using clock.birth_period
  have hStockSep : Disjoint held.carriers F.born.carriers :=
    PositiveArrayStage.newborn_carriers_disjoint_of_complement hScale (hBirth.newborn_fits_complement hStrict)
  let reflected := if reverse then F.born.waitingDual M else F.born
  have hCarrier : reflected.carriers = F.born.carriers := by cases reverse <;> rfl
  have hPlacement : ∃ Y : EndpointArrayPlacement compartments reverse arrayGap reflected,
      ∀ p ∈ F.born.carriers, (Y.tag p).1 = some event := by
    obtain ⟨Y, hy⟩ := F.exists_birthPlacement hPeriod
    exact ⟨Y, fun p hp => hy p (hCarrier.symm ▸ hp)⟩
  have nextStock := H.afterBirth event hEvent F.catalogue hOrigin (F.cut_count.trans hCuts)
    (fun z => (F.local_count z).trans hLocal) hRoom hPlacement
    hStockSep hKeys hOld hNew
  exact ⟨batch, next, hStrictRight, hBank, ⟨nextStock⟩, hLocalPositive⟩

end ContinuousRectangleTilings.LiteralCohortTags.ActualOrdinaryBirth
