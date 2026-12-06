import Theorems.RectangleTilingsActualOrdinaryShortPlan
import Theorems.RectangleTilingsPositiveOrdinaryBankRegistry

/-! Select and extend the actual short plan before compiling its positive
native collar. Both operations use precisely the same original outlets and
preselected parking addresses. -/
set_option autoImplicit false
set_option maxHeartbeats 8800000
noncomputable section

namespace ContinuousRectangleTilings.ProjectedArray.InwardOrdinaryParkingSelection

open LiteralMoviePorts
open scoped Classical

variable {τ κ : Type} {P : Finset (Box 4)} {M mesh : ℕ+} {movie : Fin 4}
  {phase : Site 3} {A : HalfOpenLatticeBox 3} {I : Finset τ} {J : Finset κ}
  {obs : κ → HalfOpenLatticeBox 3} {side gap margin ports : ℕ}
  (L : PreselectedTransverseLanes mesh phase A I J obs side gap margin)
  {lo hi : ℤ} {C : LiteralMovieChronology lo hi M}
  (address : Fin C.count × Fin ports ↪ τ) (k : Fin C.count)
  {face : ℤ} {upper countBound : ℕ} {forward : Bool} {U : Finset (Site 4)}
  (T : LiteralMoviePorts M movie face upper countBound forward U) (hCount : T.count ≤ ports)
  {birth park : EventInterval} {physical : Finset (Site 4)} {native prior released : Finset (Site 3)}
  (clock : InwardOrdinaryCellShape (movie := movie) C k A.finsetCells birth park physical native released)
  {scale : ℕ} (born held : ArrayBoundary P movie scale)

theorem exists_from_timedBank
    {terminal slot transverse slotNeed bridgeFloor : ℕ}
    (build : ActualCapTimedBankCompiler P M movie terminal slot transverse) (hSlot : slotNeed ≤ slot)
    (buildBridge : ∀ X : StraightMovieBridge M movie,
      (∀ j, j ≠ X.outgoing.normal →
        (bridgeFloor : ℤ) ≤ X.outgoing.footprint.upper j - X.outgoing.footprint.lower j) →
      FiniteRegionTiling P X.cells)
    (hKey : ∀ p : Fin T.count, address (k, p.castLE hCount) ∈ I)
    (slack : ℕ) (hSome : 0 < T.count) (hTime : T.count * slot ≤ park.width)
    (hFace : park.lower = if forward then face else -face)
    (hSide : upper + (M : ℕ) + 2 * slack ≤ side) (hGap : gap ≤ slack)
    (hNest : ∀ p, (T.orientedParkingClip p).footprint.IsNestedIn A)
    (hWide : ∀ p j, j ≠ (T.orientedParkingClip p).normal →
      ((max transverse bridgeFloor : ℕ) : ℤ) ≤
        (T.orientedParkingClip p).footprint.upper j - (T.orientedParkingClip p).footprint.lower j)
    (hAway : ∀ p q, q ∈ I → ∀ n, Disjoint (L.box (q, n)).finsetCells (T.orientedParkingClip p).footprint.finsetCells)
    (avoidsPhysical : ∀ p : Fin T.count, ∀ X : StraightMovieBridge M movie,
      X.outgoing.footprint.IsNestedIn (L.box (address (k, p.castLE hCount), (T.orientedParkingClip p).normal)) →
      Disjoint X.cells physical)
    (positiveCollar : ∀ plan : T.OrientedUnaryParkingPlan (P := P) A J obs park park.upper gap margin terminal slotNeed,
      (∀ p : Fin T.count, (plan.parking.parked p).footprint.IsNestedIn
        (L.box (address (k, p.castLE hCount), (T.orientedParkingClip p).normal))) →
      ∀ store : ArrayBoundary P movie scale,
        store.carriers = held.carriers ∪ born.carriers →
        store.footprintSupport = held.footprintSupport ∪ born.footprintSupport →
        (∀ p ∈ store.carriers, store.height p ≤ (M : ℕ)) →
        finiteRegionCharge (deleteAxisPalette P movie) (A.finsetCells \ ((native ∪ prior) ∪ store.footprintSupport)) = 0 →
        PositiveArrayStage A.finsetCells store store
          (extrudedRegion movie park.lower plan.chronology.height (native ∪ prior) ∪
            plan.steps.literalBridgeCells.filter (fun u => park.lower ≤ u movie ∧ u movie < park.upper))
          park.lower plan.chronology.height) :
    Nonempty (InwardOrdinaryParkingSelection (P := P) L address k T hCount
      (prior := prior) (terminal := terminal) (slotNeed := slotNeed) (inset := slack) clock born held) := by
  have hTrans (p : Fin T.count) (j : Fin 3) (hj : j ≠ (T.orientedParkingClip p).normal) :
      (transverse : ℤ) ≤ (T.orientedParkingClip p).footprint.upper j - (T.orientedParkingClip p).footprint.lower j :=
    (Int.ofNat_le.mpr (le_max_left _ _)).trans (hWide p j hj)
  obtain ⟨Q, hDest, hInset⟩ := build.short_ordinaryPlan_withInset hSlot L T address k hCount hKey park slack
    hSome hTime hFace clock.park_period hSide hGap hNest hTrans hAway
  refine ⟨⟨Q, hKey, hDest, hInset, ?_, ?_, positiveCollar Q hDest⟩⟩
  · intro p
    apply buildBridge
    intro j hj
    change j ≠ (Q.steps.Y p).outgoing.normal at hj
    change (bridgeFloor : ℤ) ≤ (Q.steps.Y p).outgoing.footprint.upper j - (Q.steps.Y p).outgoing.footprint.lower j
    rw [Q.steps.departingExact] at hj ⊢
    change j ≠ (T.orientedParkingClip p.val).normal at hj
    change (bridgeFloor : ℤ) ≤ (Q.parking.parked p.val).footprint.upper j - (Q.parking.parked p.val).footprint.lower j
    rw [Q.parking.parked_width]
    exact (Int.ofNat_le.mpr (le_max_right _ _)).trans (hWide p.val j hj)
  · intro p
    apply avoidsPhysical p.val
    change (Q.steps.Y p).outgoing.footprint.IsNestedIn _
    rw [Q.steps.departingExact]
    exact hDest p.val

end ContinuousRectangleTilings.ProjectedArray.InwardOrdinaryParkingSelection
