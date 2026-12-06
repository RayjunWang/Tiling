import Theorems.RectangleTilingsActualBankStockAtlas
import Theorems.RectangleTilingsCausalOrdinaryOwnership
import Theorems.RectangleTilingsPositiveAppendedOrdinaryRecoding

/-! One nonempty ordinary cell produces its actual positive stage, exact
stable bank certificate, and original wrapped-run ownership together. -/
set_option autoImplicit false
set_option maxHeartbeats 9200000
noncomputable section

namespace ContinuousRectangleTilings.ProjectedArray.OutsideCellBatch

open scoped Classical

structure OwnedBankCell {M mesh : ℕ+} {movie : Fin 4} {start finish : ℤ} {C : LiteralMovieChronology start finish M}
    {τ κ : Type} {phase : Site 3} {A : HalfOpenLatticeBox 3} {I : Finset τ} {J : Finset κ}
    {O : κ → HalfOpenLatticeBox 3} {side gap margin ports : ℕ} {P : Finset (Box 4)}
    (L : PreselectedTransverseLanes mesh phase A I J O side gap margin)
    (address : Fin C.count × Fin ports ↪ τ) (stock : PeriodicMovieClip M movie → Prop) (terminalWidth inset : ℕ) (physical owner : Finset (Site 4))
    {k : Fin C.count} (batch : OutsideCellBatch C movie A.finsetCells k) where
  bank : FixedBankCertificate (P := P) L address batch
  ownership : batch.channelCells ∩ physical = owner
  originalStock : ∀ p, stock (batch.original p).outgoing
  parkedArrival : ∀ p, (batch.parked p).arrival = finish
  parkedInset : ∀ p, (batch.parked p).outgoing.BankInset
    (L.box (address (k, p.castLE bank.count_le), (batch.parked p).outgoing.normal)) inset
  parkedWidth : ∀ p, terminalWidth ≤ (batch.parked p).arrivalWidth ∧ (batch.parked p).arrivalWidth < terminalWidth + (M : ℕ)

def OwnedBankCell.empty {M mesh : ℕ+} {movie : Fin 4} {start finish : ℤ} {C : LiteralMovieChronology start finish M}
    {τ κ : Type} {phase : Site 3} {A : HalfOpenLatticeBox 3} {I : Finset τ} {J : Finset κ}
    {O : κ → HalfOpenLatticeBox 3} {side gap margin ports : ℕ} {P : Finset (Box 4)}
    (L : PreselectedTransverseLanes mesh phase A I J O side gap margin)
    (address : Fin C.count × Fin ports ↪ τ) (stock : PeriodicMovieClip M movie → Prop) (terminalWidth inset : ℕ)
    (physical : Finset (Site 4)) (k : Fin C.count) :
    OwnedBankCell (P := P) L address stock terminalWidth inset physical ∅ (OutsideCellBatch.empty (movie := movie) k) :=
  ⟨FixedBankCertificate.empty L address k, by simp, fun p => Fin.elim0 p, fun p => Fin.elim0 p, fun p => Fin.elim0 p, fun p => Fin.elim0 p⟩

end ContinuousRectangleTilings.ProjectedArray.OutsideCellBatch

namespace ContinuousRectangleTilings.ProjectedArray.LiteralMoviePorts

open OutsideCellBatch
open scoped Classical

variable {M : ℕ+} {movie : Fin 4} {face : ℤ} {upper leftBound rightBound : ℕ}
  {forward : Bool} {U V : Finset (Site 4)}
  (ordinary : LiteralMoviePorts M movie face upper leftBound forward U)
  (run : LiteralMoviePorts M movie face upper rightBound forward V)
  (hDis : Disjoint U V)

theorem positive_ownedBankOrdinaryRecoding
    {P : Finset (Box 4)} {κ : Type} {A : HalfOpenLatticeBox 3} {J : Finset κ}
    {obstacle : κ → HalfOpenLatticeBox 3} {park : EventInterval}
    {gap margin minWidth slotNeed : ℕ}
    (Q : OrientedUnaryParkingPlan (P := P) (ordinary.append run hDis) A J obstacle park park.upper
      gap margin minWidth slotNeed)
    {lo hi : ℤ} {C : LiteralMovieChronology lo hi M} (k : Fin C.count)
    {τ : Type} {mesh : ℕ+} {phase : Site 3} {keys : Finset τ} {side ports inset : ℕ}
    (L : PreselectedTransverseLanes mesh phase A keys J obstacle side gap margin)
    (address : Fin C.count × Fin ports ↪ τ)
    (hCount : (ordinary.append run hDis).count ≤ ports)
    (hKey : ∀ p : Fin (ordinary.append run hDis).count, address (k, p.castLE hCount) ∈ keys)
    (hDest : ∀ p : Fin (ordinary.append run hDis).count, (Q.parking.parked p).footprint.IsNestedIn
      (L.box (address (k, p.castLE hCount), ((ordinary.append run hDis).orientedParkingClip p).normal)))
    (hInset : ∀ p : Fin (ordinary.append run hDis).count, (Q.parking.parked p).BankInset
      (L.box (address (k, p.castLE hCount), (Q.parking.parked p).normal)) inset)
    (hP : TwoAxisCondition P) (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ))
    (hMinWidth : 0 < minWidth) (hTime : park.upper ≤ hi) (hPhase : park.upper ≡ hi [ZMOD (M : ℤ)])
    (hPositive : ∀ p, FiniteRegionTiling P (Q.steps.laterBridge hi hTime hPhase p).cells)
    (birth : EventInterval) (hStart : birth.lower = (C.cell k.val).lower)
    (hCut : birth.upper = park.lower) (hEnd : park.upper = (C.cell k.val).upper)
    (physical : Finset (Site 4)) (native prior released : Finset (Site 3))
    (hPrior : prior ⊆ A.finsetCells)
    (hExterior : (if forward then U else reflectRegion movie 0 U) ⊆
      extrudedRegion movie birth.lower birth.width A.finsetCells)
    (hExteriorApart : ∀ p : Fin ordinary.count, Disjoint (ordinary.orientedParkingClip p).footprint.finsetCells
      ((native ∪ prior) ∪ released))
    (hReleased : released ⊆ A.finsetCells \ (native ∪ prior))
    (hRunCells : ∀ p : Fin run.count, (run.orientedParkingClip p).movieCells ⊆ physical)
    (hRunFoot : ∀ p : Fin run.count, (run.orientedParkingClip p).footprint.finsetCells ⊆ released)
    (hRunStart : ∀ p : Fin run.count, birth.lower ≤ (run.orientedParkingClip p).start)
    (hBirthSlice : maskedMovieSlice movie (park.lower - 1) physical A.finsetCells = native ∪ released)
    (hParkPhysical : physical ∩ extrudedRegion movie park.lower park.width A.finsetCells =
      extrudedRegion movie park.lower park.width native)
    (hPair : Pairwise fun p q : Fin (ordinary.append run hDis).count =>
      Disjoint ((ordinary.append run hDis).orientedParkingClip p).footprint.finsetCells
        ((ordinary.append run hDis).orientedParkingClip q).footprint.finsetCells)
    (hReleasedPositive : FiniteRegionTiling (deleteAxisPalette P movie) released)
    {scale : ℕ} (held born : ArrayBoundary P movie scale)
    (hScale : 0 < scale) (hBirthPeriod : (M : ℕ) ∣ birth.width) (hBirthHeight : (M : ℕ) ≤ birth.width)
    (hParkHeight : 0 < park.width) (hHeld : held.footprintSupport ⊆ A.finsetCells)
    (hBorn : born.Fits (A.finsetCells \ held.footprintSupport) birth.width)
    (hStrictBorn : ∀ p ∈ born.carriers, born.height p < birth.width)
    (stock : PeriodicMovieClip M movie → Prop)
    (hStock : ∀ p, stock ((ordinary.append run hDis).orientedParkingClip p))
    (hExteriorOwner : Disjoint (if forward then U else reflectRegion movie 0 U) physical)
    (hClipNative : ∀ p : Fin (ordinary.append run hDis).count,
      Disjoint ((ordinary.append run hDis).orientedParkingClip p).footprint.finsetCells native)
    (hClipBank : ∀ p : Fin (ordinary.append run hDis).count, ∀ q ∈ keys, ∀ n,
      Disjoint (L.box (q, n)).finsetCells ((ordinary.append run hDis).orientedParkingClip p).footprint.finsetCells)
    (hParkedOwner : ∀ p, Disjoint (Q.steps.laterBridge hi hTime hPhase p).cells physical) :
    let base := A.finsetCells
    let slab := extrudedRegion movie birth.lower birth.width base
    let old := extrudedRegion movie birth.lower birth.width held.footprintSupport
    let mask := ((physical ∩ slab) ∪ extrudedRegion movie birth.lower birth.width prior) ∪
      (if forward then U else reflectRegion movie 0 U)
    Disjoint mask old →
    PositiveArrayStage base (ArrayBoundary.empty P movie scale) born (mask ∪ old) birth.lower birth.width →
    (∀ store : ArrayBoundary P movie scale,
      store.carriers = held.carriers ∪ born.carriers →
      store.footprintSupport = held.footprintSupport ∪ born.footprintSupport →
      (∀ p ∈ store.carriers, store.height p ≤ (M : ℕ)) →
      finiteRegionCharge (deleteAxisPalette P movie) (base \ ((native ∪ prior) ∪ store.footprintSupport)) = 0 →
      PositiveArrayStage base store store
        (extrudedRegion movie park.lower Q.chronology.height (native ∪ prior) ∪
          Q.steps.literalBridgeCells.filter (fun u => park.lower ≤ u movie ∧ u movie < park.upper))
        park.lower Q.chronology.height) →
    ∃ batch : OutsideCellBatch C movie base k, batch.StrictAtRight ∧
      Nonempty (OwnedBankCell (P := P) L address stock minWidth inset physical (if forward then V else reflectRegion movie 0 V) batch) ∧
      ∃ next : ArrayBoundary P movie scale, next.carriers = held.carriers ∪ born.carriers ∧
        (∀ p ∈ held.carriers, Nat.ModEq M (next.height p) (held.height p)) ∧
        (∀ p ∈ born.carriers, next.height p = born.height p) ∧ CellPositive physical prior batch held next := by
  intro base slab old mask hClear hBirth build
  let good (batch : OutsideCellBatch C movie A.finsetCells k) :=
    Nonempty (OwnedBankCell (P := P) L address stock minWidth inset physical (if forward then V else reflectRegion movie 0 V) batch)
  let T := ordinary.append run hDis
  obtain ⟨_, hInside, _, _, _, _, _, _⟩ :=
    ordinary.appended_source_requirements run hDis Q birth hCut physical native prior released hExterior
      hExteriorApart hReleased hRunCells hRunFoot hRunStart
  have hOwnedRun : (if forward then V else reflectRegion movie 0 V) ⊆ physical := by
    rw [← run.orientedParkingClip_cover]
    exact Finset.biUnion_subset.mpr (fun p _ => hRunCells p)
  have hOwned := ordinary.appended_sources_owned_cells run hDis physical hExteriorOwner hOwnedRun
  have hGood (hs : ∀ p : Fin T.count, (C.cell k.val).lower ≤ (T.orientedParkingClip p).start) :
      good ((Q.extendArrival hi hTime hPhase hPositive).toOutsideCellBatch k hs
        (hStart.symm.le.trans (birth.ordered.trans hCut.le)) hEnd.le le_rfl) := by
    let hBefore := hStart.symm.le.trans (birth.ordered.trans hCut.le)
    let R := Q.extendArrival hi hTime hPhase hPositive
    have hEdge (p : Fin T.count) : (R.steps.Y ⟨p, Finset.mem_univ _⟩).arrival = hi :=
      congrArg PeriodicMovieClip.start (R.steps.parkedExact ⟨p, Finset.mem_univ _⟩)
    have hSize (p : Fin T.count) : minWidth ≤ (R.steps.Y ⟨p, Finset.mem_univ _⟩).arrivalWidth ∧
        (R.steps.Y ⟨p, Finset.mem_univ _⟩).arrivalWidth < minWidth + (M : ℕ) := by
      have he : (R.steps.Y ⟨p, Finset.mem_univ _⟩).arrivalWidth = R.steps.finalWidth ⟨p, Finset.mem_univ _⟩ :=
        congrArg PeriodicMovieClip.width (R.steps.parkedExact ⟨p, Finset.mem_univ _⟩)
      rw [he]
      exact (R.steps.widths ⟨p, Finset.mem_univ _⟩).2.2.2.2
    refine ⟨⟨Q.extended_fixedBankCertificate L address k hCount hTime hPhase hPositive hs hBefore hEnd.le
      hP hM hKey hDest hInside hClipBank hPair,
      (Q.extended_batch_owned k hTime hPhase hPositive hs hBefore hEnd.le physical native hParkPhysical
        hInside hClipNative hParkedOwner).trans hOwned, fun p => by
        rw [(Q.extendArrival hi hTime hPhase hPositive).toOutsideCellBatch_source k hs hBefore hEnd.le le_rfl p]
        exact hStock p, hEdge, ?_, hSize⟩⟩
    intro p
    change (R.steps.Y ⟨p, Finset.mem_univ _⟩).outgoing.BankInset
      (L.box (address (k, p.castLE hCount), (R.steps.Y ⟨p, Finset.mem_univ _⟩).outgoing.normal)) inset
    rw [R.steps.departingExact]
    exact hInset p
  obtain ⟨batch, hStrict, hBank, _, hNext⟩ :=
    ordinary.positive_appendedOrdinaryRecoding run hDis Q k hP hM hMinWidth hTime hPhase hPositive birth
      hStart hCut hEnd physical native prior released hPrior hExterior hExteriorApart hReleased
      hRunCells hRunFoot hRunStart hBirthSlice hParkPhysical hPair hReleasedPositive held born hScale
      hBirthPeriod hBirthHeight hParkHeight hHeld hBorn hStrictBorn good hGood hClear hBirth build
  exact ⟨batch, hStrict, hBank, hNext⟩

end ContinuousRectangleTilings.ProjectedArray.LiteralMoviePorts
