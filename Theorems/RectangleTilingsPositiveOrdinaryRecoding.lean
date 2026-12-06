import Theorems.RectangleTilingsCausalOutsideBirthRecoding
import Theorems.RectangleTilingsExtendLocalParking
import Theorems.RectangleTilingsOutsideCellSourceReadback

/-! Join the actual ordinary emitter to its positive recoding collar.
The collar uses the same connectors that continue to the outside edge. -/

set_option autoImplicit false
set_option maxHeartbeats 8400000
noncomputable section

namespace ContinuousRectangleTilings.ProjectedArray.LiteralMoviePorts.OrientedUnaryParkingPlan

open OutsideCellBatch
open scoped Classical

variable {κ : Type} {P : Finset (Box 4)} {M : ℕ+} {movie : Fin 4}
  {face : ℤ} {upper countBound : ℕ} {forward : Bool} {U : Finset (Site 4)}
  {T : LiteralMoviePorts M movie face upper countBound forward U}
  {A : HalfOpenLatticeBox 3} {J : Finset κ} {obstacle : κ → HalfOpenLatticeBox 3}
  {W : EventInterval} {gap margin minWidth slotNeed : ℕ}
  (Q : OrientedUnaryParkingPlan (P := P) T A J obstacle W W.upper gap margin minWidth slotNeed)
  {lo hi : ℤ} {C : LiteralMovieChronology lo hi M} (k : Fin C.count)

theorem positiveOrdinaryRecoding
    (hP : TwoAxisCondition P) (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ))
    (hMinWidth : 0 < minWidth) (later : ℤ) (hTime : W.upper ≤ later)
    (hPhase : W.upper ≡ later [ZMOD (M : ℤ)]) (hArrive : hi ≤ later)
    (hPositive : ∀ p, FiniteRegionTiling P (Q.steps.laterBridge later hTime hPhase p).cells)
    (V : EventInterval) (hStart : V.lower = (C.cell k.val).lower)
    (hBetween : V.upper = W.lower) (hEnd : W.upper = (C.cell k.val).upper)
    (hSource : ∀ p, (C.cell k.val).lower ≤ (T.orientedParkingClip p).start)
    (hSourceHeight : ∀ p, 0 < (T.orientedParkingClip p).width)
    (hSourceInside : ∀ p, (T.orientedParkingClip p).footprint.finsetCells ⊆ A.finsetCells)
    (physical : Finset (Site 4)) (prior native released : Finset (Site 3))
    (external : Finset (Fin T.count)) (hPrior : prior ⊆ A.finsetCells)
    (hSourcesInBirth : ∀ p ∈ external, (T.orientedParkingClip p).movieCells ⊆
      extrudedRegion movie V.lower V.width A.finsetCells)
    (hWrapped : ∀ p : Fin T.count, p ∉ external →
      (Q.steps.X ⟨p, Finset.mem_univ _⟩).cells ∩ extrudedRegion movie V.lower V.width A.finsetCells ⊆ physical)
    (hReleased : ∀ p : Fin T.count, p ∉ external → (T.orientedParkingClip p).footprint.finsetCells ⊆ released)
    (hBirthSlice : maskedMovieSlice movie (W.lower - 1) physical A.finsetCells = native ∪ released)
    (hParkPhysical : physical ∩ extrudedRegion movie W.lower W.width A.finsetCells =
      extrudedRegion movie W.lower W.width native)
    (hExternalPair : (external : Set (Fin T.count)).PairwiseDisjoint
      fun p => (T.orientedParkingClip p).footprint.finsetCells)
    (hReleasedZero : finiteRegionCharge (deleteAxisPalette P movie) released = 0)
    (hReleasedDisjoint : Disjoint released (external.biUnion (fun p => (T.orientedParkingClip p).footprint.finsetCells)))
    (hTemporary : released ∪ external.biUnion (fun p => (T.orientedParkingClip p).footprint.finsetCells) ⊆
      A.finsetCells \ (native ∪ prior))
    {scale : ℕ} (held born : ArrayBoundary P movie scale)
    (hScale : 0 < scale) (hVPeriod : (M : ℕ) ∣ V.width) (hVHeight : (M : ℕ) ≤ V.width)
    (hWHeight : 0 < W.width) (hHeld : held.footprintSupport ⊆ A.finsetCells)
    (hBorn : born.Fits (A.finsetCells \ held.footprintSupport) V.width)
    (hStrictBorn : ∀ p ∈ born.carriers, born.height p < V.width) :
    let long := Q.extendArrival later hTime hPhase hPositive
    let hStart' := hStart.symm.le.trans (V.ordered.trans hBetween.le)
    let batch := long.toOutsideCellBatch k hSource hStart' hEnd.le hArrive
    let base := A.finsetCells
    let slab := extrudedRegion movie V.lower V.width base
    let old := extrudedRegion movie V.lower V.width held.footprintSupport
    let birthMask := ((physical ∩ slab) ∪ extrudedRegion movie V.lower V.width prior) ∪
      external.biUnion (fun p => (T.orientedParkingClip p).movieCells)
    Disjoint birthMask old →
    PositiveArrayStage base (ArrayBoundary.empty P movie scale) born (birthMask ∪ old) V.lower V.width →
    (∀ store : ArrayBoundary P movie scale,
      store.carriers = held.carriers ∪ born.carriers →
      store.footprintSupport = held.footprintSupport ∪ born.footprintSupport →
      (∀ p ∈ store.carriers, store.height p ≤ (M : ℕ)) →
      finiteRegionCharge (deleteAxisPalette P movie) (base \ ((native ∪ prior) ∪ store.footprintSupport)) = 0 →
      PositiveArrayStage base store store
        (extrudedRegion movie W.lower Q.chronology.height (native ∪ prior) ∪
          Q.steps.literalBridgeCells.filter (fun u => W.lower ≤ u movie ∧ u movie < W.upper))
        W.lower Q.chronology.height) →
    batch.StrictAtRight ∧ ∃ next : ArrayBoundary P movie scale, next.carriers = held.carriers ∪ born.carriers ∧
      (∀ p ∈ held.carriers, Nat.ModEq M (next.height p) (held.height p)) ∧
      (∀ p ∈ born.carriers, next.height p = born.height p) ∧ CellPositive physical prior batch held next := by
  intro long hStart' batch base slab old birthMask hClear hStage build
  have hBirth := long.cellWorld_birthMask k hSource hStart' hEnd.le hArrive external physical prior V
    ⟨hStart.symm.le, hBetween⟩ hPrior hSourcesInBirth hWrapped
  have hFace : (C.cell k.val).lower ≤ W.lower - 1 := by
    have hv := V.width_cast
    have hp := Int.natCast_pos.mpr (M.pos.trans_le hVHeight)
    omega
  have hEmission := long.cellWorld_emissionMask k hSource hStart' hEnd.le hArrive external physical prior native released
    hPrior hFace hSourceHeight hSourceInside hReleased hBirthSlice
  have hPark := long.cellWorld_parkingMask k hSource hStart' hEnd.le hArrive physical prior native
    hPrior hSourceInside hParkPhysical
  have hTemporaryZero : finiteRegionCharge (deleteAxisPalette P movie)
      (released ∪ external.biUnion (fun p => (T.orientedParkingClip p).footprint.finsetCells)) = 0 := by
    rw [finiteRegionCharge_union _ _ _ hReleasedDisjoint, hReleasedZero,
      PeriodicMovieClip.footprints_neutral external T.orientedParkingClip hP hM hExternalPair, zero_add]
  refine ⟨long.toOutsideCellBatch_strict_edge k hSource hStart' hEnd.le hArrive hMinWidth, ?_⟩
  apply CellPositive.of_birth_and_neutral_recoding physical prior batch held born V W hStart hBetween hEnd
    hScale (fun R hR => hM R hR movie) hVPeriod hVHeight hWHeight hHeld hBorn hStrictBorn
    (native ∪ prior) (released ∪ external.biUnion (fun p => (T.orientedParkingClip p).footprint.finsetCells))
    hTemporary hTemporaryZero
  · rw [hBirth]
    exact hClear
  · rw [hBirth]
    exact hStage
  · exact hEmission
  · intro store hKeys hSupport hHeight hZero
    rw [hPark]
    change PositiveArrayStage base store store
      (extrudedRegion movie W.lower W.width (native ∪ prior) ∪ long.bridgeCells.filter
        (fun u => W.lower ≤ u movie ∧ u movie < W.upper)) W.lower W.width
    rw [Q.extendArrival_window later hTime hPhase hPositive, ← Q.chronology_height_eq]
    exact build store hKeys hSupport hHeight hZero

end ContinuousRectangleTilings.ProjectedArray.LiteralMoviePorts.OrientedUnaryParkingPlan
