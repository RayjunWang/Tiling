import Theorems.RectangleTilingsActualInwardOrdinaryCellShape
import Theorems.RectangleTilingsOwnedCausalOrdinaryHalves
import Theorems.RectangleTilingsOrdinaryBirthFreshCarriers

/-! Compile either actual local parking branch and update the same
chronological held stock. If an event emits no rods, its real birth and
positive waiting collar still run at the selected clock. -/
set_option autoImplicit false
set_option maxHeartbeats 10500000
noncomputable section

namespace ContinuousRectangleTilings.ProjectedArray

open OutsideCellBatch LiteralMoviePorts
open scoped Classical

variable {P : Finset (Box 4)} {M mesh : ℕ+} {movie : Fin 4} {lo hi : ℤ}
  {C : LiteralMovieChronology lo hi M} {A : HalfOpenLatticeBox 3} {τ κ : Type} {phase : Site 3}
  {keys : Finset τ} {J : Finset κ} {obs : κ → HalfOpenLatticeBox 3} {side gap margin ports : ℕ}
  (L : PreselectedTransverseLanes mesh phase A keys J obs side gap margin)
  (address : Fin C.count × Fin ports ↪ τ) (k : Fin C.count)
  {face : ℤ} {upper countBound : ℕ} {forward : Bool} {U : Finset (Site 4)}
  (T : LiteralMoviePorts M movie face upper countBound forward U)
  (hCount : T.count ≤ ports) {birth park : EventInterval}
  {physical : Finset (Site 4)} {native prior released : Finset (Site 3)} {scale terminal slotNeed inset : ℕ}
  (clock : InwardOrdinaryCellShape (movie := movie) C k A.finsetCells birth park physical native released)

structure InwardOrdinaryParkingSelection (born held : ArrayBoundary P movie scale) where
  plan : OrientedUnaryParkingPlan (P := P) T A J obs park park.upper gap margin terminal slotNeed
  key : ∀ p : Fin T.count, address (k, p.castLE hCount) ∈ keys
  dest : ∀ p : Fin T.count, (plan.parking.parked p).footprint.IsNestedIn
    (L.box (address (k, p.castLE hCount), (T.orientedParkingClip p).normal))
  inset_proof : ∀ p : Fin T.count, (plan.parking.parked p).BankInset
    (L.box (address (k, p.castLE hCount), (plan.parking.parked p).normal)) inset
  extend : ∀ p, FiniteRegionTiling P (plan.steps.laterBridge hi clock.park_before_finish clock.park_finish_phase p).cells
  avoids : ∀ p, Disjoint (plan.steps.laterBridge hi clock.park_before_finish clock.park_finish_phase p).cells physical
  collar : ∀ store : ArrayBoundary P movie scale,
    store.carriers = held.carriers ∪ born.carriers →
    store.footprintSupport = held.footprintSupport ∪ born.footprintSupport →
    (∀ p ∈ store.carriers, store.height p ≤ (M : ℕ)) →
    finiteRegionCharge (deleteAxisPalette P movie) (A.finsetCells \ ((native ∪ prior) ∪ store.footprintSupport)) = 0 →
    PositiveArrayStage A.finsetCells store store
      (extrudedRegion movie park.lower plan.chronology.height (native ∪ prior) ∪
        plan.steps.literalBridgeCells.filter (fun u => park.lower ≤ u movie ∧ u movie < park.upper))
      park.lower plan.chronology.height

namespace InwardOrdinaryCellShape

theorem compile_ownedCell
    {leftBound rightBound : ℕ} {ordinaryRegion runRegion : Finset (Site 4)}
    (ordinary : LiteralMoviePorts M movie face upper leftBound forward ordinaryRegion)
    (run : LiteralMoviePorts M movie face upper rightBound forward runRegion)
    (hDis : Disjoint ordinaryRegion runRegion)
    (hPorts : (ordinary.append run hDis).count ≤ ports)
    {k : Fin C.count} {birth park : EventInterval} {physical : Finset (Site 4)}
    {native prior released : Finset (Site 3)} {scale terminal slotNeed inset : ℕ}
    (clock : InwardOrdinaryCellShape (movie := movie) C k A.finsetCells birth park physical native released)
    (hP : TwoAxisCondition P) (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ))
    (hTerminal : 0 < terminal) (hScale : 0 < scale)
    (hPrior : prior ⊆ A.finsetCells) (hRelease : released ⊆ A.finsetCells \ (native ∪ prior))
    (hReleasedPositive : FiniteRegionTiling (deleteAxisPalette P movie) released)
    (held born : ArrayBoundary P movie scale)
    (hHeld : held.footprintSupport ⊆ A.finsetCells)
    (hStrictBorn : ∀ p ∈ born.carriers, born.height p < birth.width)
    (stock : PeriodicMovieClip M movie → Prop)
    (hStock : ∀ p, stock ((ordinary.append run hDis).orientedParkingClip p))
    (hExterior : (if forward then ordinaryRegion else reflectRegion movie 0 ordinaryRegion) ⊆
      extrudedRegion movie birth.lower birth.width A.finsetCells)
    (hExteriorOwner : Disjoint (if forward then ordinaryRegion else reflectRegion movie 0 ordinaryRegion) physical)
    (hExteriorApart : ∀ p : Fin ordinary.count, Disjoint (ordinary.orientedParkingClip p).footprint.finsetCells
      ((native ∪ prior) ∪ released))
    (hRunCells : ∀ p : Fin run.count, (run.orientedParkingClip p).movieCells ⊆ physical)
    (hRunFoot : ∀ p : Fin run.count, (run.orientedParkingClip p).footprint.finsetCells ⊆ released)
    (hRunStart : ∀ p : Fin run.count, birth.lower ≤ (run.orientedParkingClip p).start)
    (hPair : Pairwise fun p q : Fin (ordinary.append run hDis).count =>
      Disjoint ((ordinary.append run hDis).orientedParkingClip p).footprint.finsetCells
        ((ordinary.append run hDis).orientedParkingClip q).footprint.finsetCells)
    (hClipNative : ∀ p : Fin (ordinary.append run hDis).count,
      Disjoint ((ordinary.append run hDis).orientedParkingClip p).footprint.finsetCells native)
    (hClipBank : ∀ p : Fin (ordinary.append run hDis).count, ∀ q ∈ keys, ∀ n,
      Disjoint (L.box (q, n)).finsetCells ((ordinary.append run hDis).orientedParkingClip p).footprint.finsetCells)
    (select : 0 < (ordinary.append run hDis).count →
      Nonempty (InwardOrdinaryParkingSelection (P := P) L address k (ordinary.append run hDis) hPorts
        (prior := prior) (terminal := terminal) (slotNeed := slotNeed) (inset := inset) clock born held)) :
    let base := A.finsetCells
    let slab := extrudedRegion movie birth.lower birth.width base
    let old := extrudedRegion movie birth.lower birth.width held.footprintSupport
    let mask := ((physical ∩ slab) ∪ extrudedRegion movie birth.lower birth.width prior) ∪
      (if forward then ordinaryRegion else reflectRegion movie 0 ordinaryRegion)
    Disjoint mask old →
    PositiveArrayStage base (ArrayBoundary.empty P movie scale) born (mask ∪ old) birth.lower birth.width →
    ∃ batch : OutsideCellBatch C movie base k, ∃ next : ArrayBoundary P movie scale,
      batch.StrictAtRight ∧
      Nonempty (OwnedBankCell (P := P) L address stock terminal inset physical
        (if forward then runRegion else reflectRegion movie 0 runRegion) batch) ∧
      next.carriers = held.carriers ∪ born.carriers ∧
      (∀ p ∈ held.carriers, Nat.ModEq M (next.height p) (held.height p)) ∧
      (∀ p ∈ born.carriers, next.height p = born.height p) ∧
      CellPositive physical prior batch held next := by
  intro base slab old mask hDisMask hBirth
  let T := ordinary.append run hDis
  have hBorn := hBirth.newborn_fits_complement hStrictBorn
  by_cases hp : 0 < T.count
  · obtain ⟨Q⟩ := select hp
    obtain ⟨D, hStrict, hBank, next, hKeys, hOld, hNew, hPositive⟩ :=
      ordinary.positive_ownedBankOrdinaryRecoding run hDis Q.plan k L address hPorts Q.key Q.dest Q.inset_proof hP hM hTerminal
        clock.park_before_finish clock.park_finish_phase Q.extend birth clock.birth_start clock.birth_end clock.park_end
        physical native prior released hPrior hExterior hExteriorApart hRelease hRunCells hRunFoot hRunStart
        clock.emission clock.stationary hPair hReleasedPositive held born hScale clock.birth_period clock.birth_large
        clock.park_pos hHeld hBorn hStrictBorn stock hStock hExteriorOwner hClipNative hClipBank Q.avoids
        hDisMask hBirth Q.collar
    exact ⟨D, next, hStrict, hBank, hKeys, hOld, hNew, hPositive⟩
  · have hEmpty : ordinaryRegion ∪ runRegion = ∅ := by
      rw [← T.cover]
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro u hu
      obtain ⟨p, _, _⟩ := Finset.mem_biUnion.mp hu
      exact hp (Nat.zero_lt_of_lt p.isLt)
    have hLeft : ordinaryRegion = ∅ := (Finset.union_eq_empty.mp hEmpty).1
    have hRight : runRegion = ∅ := (Finset.union_eq_empty.mp hEmpty).2
    have hMask : mask = (physical ∩ slab) ∪ extrudedRegion movie birth.lower birth.width prior := by
      cases forward <;> simp [mask, hLeft, reflectRegion]
    obtain ⟨next, hKeys, hOld, hNew, hPositive⟩ :=
      CellPositive.of_actual_streamless_ordinary physical prior native released k held born birth park
        clock.birth_start clock.birth_end clock.park_end hScale (fun R hR => hM R hR movie)
        clock.birth_period clock.birth_large clock.park_pos clock.park_period hHeld hBorn hStrictBorn hPrior
        hRelease hReleasedPositive clock.emission clock.stationary (hMask ▸ hDisMask) (hMask ▸ hBirth)
    refine ⟨OutsideCellBatch.empty k, next, fun p => Fin.elim0 p, ?_, hKeys, hOld, hNew, hPositive⟩
    have hOwner : (if forward then runRegion else reflectRegion movie 0 runRegion) = ∅ := by
      cases forward <;> simp [hRight, reflectRegion]
    rw [hOwner]
    exact ⟨OwnedBankCell.empty L address stock terminal inset physical k⟩

end InwardOrdinaryCellShape
end ContinuousRectangleTilings.ProjectedArray
