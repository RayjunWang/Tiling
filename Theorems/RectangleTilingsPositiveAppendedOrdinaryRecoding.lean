import Theorems.RectangleTilingsOrdinaryAppendedSources
import Theorems.RectangleTilingsOrdinaryBankRecodingPlan
import Theorems.RectangleTilingsActualStreamlessOrdinaryRecoding

/-! Compile the actual append of exterior birth outlets and wrapped
physical run outlets at one local recoding event. -/
set_option autoImplicit false
set_option maxHeartbeats 9000000
noncomputable section

namespace ContinuousRectangleTilings.ProjectedArray.LiteralMoviePorts

open OutsideCellBatch
open scoped Classical

variable {M : ℕ+} {movie : Fin 4} {face : ℤ} {upper leftBound rightBound : ℕ}
  {forward : Bool} {U V : Finset (Site 4)}
  (ordinary : LiteralMoviePorts M movie face upper leftBound forward U)
  (run : LiteralMoviePorts M movie face upper rightBound forward V)
  (hDis : Disjoint U V)

theorem positive_appendedOrdinaryRecoding
    {P : Finset (Box 4)} {κ : Type} {A : HalfOpenLatticeBox 3} {J : Finset κ}
    {obstacle : κ → HalfOpenLatticeBox 3} {park : EventInterval}
    {gap margin minWidth slotNeed : ℕ}
    (Q : OrientedUnaryParkingPlan (P := P) (ordinary.append run hDis) A J obstacle park park.upper
      gap margin minWidth slotNeed)
    {lo hi : ℤ} {C : LiteralMovieChronology lo hi M} (k : Fin C.count)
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
    (good : OutsideCellBatch C movie A.finsetCells k → Prop)
    (hGood : ∀ hs : ∀ p, (C.cell k.val).lower ≤ ((ordinary.append run hDis).orientedParkingClip p).start,
      good ((Q.extendArrival hi hTime hPhase hPositive).toOutsideCellBatch k hs
        (hStart.symm.le.trans (birth.ordered.trans hCut.le)) hEnd.le le_rfl)) :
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
    ∃ batch : OutsideCellBatch C movie base k, batch.StrictAtRight ∧ good batch ∧
      (∃ hc : batch.count = (ordinary.append run hDis).count,
        (∀ p : Fin batch.count, batch.original p = Q.steps.X ⟨p.cast hc, Finset.mem_univ _⟩) ∧
        ∀ p : Fin batch.count, batch.parked p = Q.steps.laterBridge hi hTime hPhase ⟨p.cast hc, Finset.mem_univ _⟩) ∧
      ∃ next : ArrayBoundary P movie scale, next.carriers = held.carriers ∪ born.carriers ∧
        (∀ p ∈ held.carriers, Nat.ModEq M (next.height p) (held.height p)) ∧
        (∀ p ∈ born.carriers, next.height p = born.height p) ∧ CellPositive physical prior batch held next := by
  intro base slab old mask hClear hBirth build
  let T := ordinary.append run hDis
  let external := ordinary.compositeLeft run hDis
  obtain ⟨hStarts, hInside, hExt, hWrapped, hInRelease, hReleaseDis, hTemporary, hExtRead⟩ :=
    ordinary.appended_source_requirements run hDis Q birth hCut physical native prior released hExterior
      hExteriorApart hReleased hRunCells hRunFoot hRunStart
  let hSource : ∀ p : Fin T.count, (C.cell k.val).lower ≤ (T.orientedParkingClip p).start :=
    fun p => hStart.symm.le.trans (hStarts p)
  let appearance := Q.extendArrival hi hTime hPhase hPositive
  let hAt : (C.cell k.val).lower ≤ park.lower := hStart.symm.le.trans (birth.ordered.trans hCut.le)
  let batch := appearance.toOutsideCellBatch k hSource hAt hEnd.le le_rfl
  have hMask : ((physical ∩ slab) ∪ extrudedRegion movie birth.lower birth.width prior) ∪
      external.biUnion (fun p => (T.orientedParkingClip p).movieCells) = mask := by
    change _ ∪ (ordinary.compositeLeft run hDis).biUnion
      (fun p => ((ordinary.append run hDis).orientedParkingClip p).movieCells) = _
    rw [hExtRead]
  have hZero : finiteRegionCharge (deleteAxisPalette P movie) released = 0 :=
    hReleasedPositive.charge_eq_zero
  have hResult := Q.positiveOrdinaryRecoding k hP hM hMinWidth hi hTime hPhase le_rfl hPositive birth
    hStart hCut hEnd hSource (fun p => T.orientedParkingClip_pos p) hInside physical prior native released
    external hPrior hExt hWrapped hInRelease hBirthSlice hParkPhysical
    (fun p _ q _ hn => hPair hn) hZero hReleaseDis hTemporary held born hScale hBirthPeriod
    hBirthHeight hParkHeight hHeld hBorn hStrictBorn (hMask.symm ▸ hClear) (hMask.symm ▸ hBirth) build
  exact ⟨batch, hResult.1, hGood hSource, ⟨rfl, fun p => rfl, fun p => rfl⟩, hResult.2⟩

end ContinuousRectangleTilings.ProjectedArray.LiteralMoviePorts
