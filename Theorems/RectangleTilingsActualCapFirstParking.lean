import Theorems.RectangleTilingsActualCapStartupScalars
import Theorems.RectangleTilingsUnaryParkingNestedRegistry

/-! Realize the first parking, with either cap-only keys or a cap and its
adjacent ordinary keys, on exactly the chosen stable bank. The native
collar uses the real parked addresses and the original emission faces. -/

set_option autoImplicit false
set_option maxHeartbeats 12000000
noncomputable section

namespace ContinuousRectangleTilings

open ProjectedArray
open scoped Classical

theorem actualCapFirstParking_onStableBank
    {P : Finset (Box 4)} {M : ℕ+} {movie : Fin 4}
    (E : ActualCapStartupScalars M) (G : ActualCapLateScalars M)
    (hTimed : ActualCapTimedBankCompiler P M movie E.minWidth E.slot E.transverse)
    {physicalBound nativeCount sourceCount : ℕ}
    (hPositive : ActualCapPositiveParkingCompiler P M movie E.minimumPort E.minimumPhysical E.rodMinimum
      E.rawBound E.minWidth E.phasePad E.clearance E.separation E.slotNeed physicalBound nativeCount sourceCount
      G.nativeGuard G.sourceGap G.positiveRoom)
    (hSlot : E.slotNeed ≤ E.slot) (hSlotM : (M : ℕ) ≤ E.slotNeed)
    {ν τ κ ζ : Type} [Fintype ν] {mesh : ℕ+} {phase : Site 3} {base : HalfOpenLatticeBox 3}
    {keys : Finset τ} {bankOwners : Finset κ} {bankObstacle : κ → HalfOpenLatticeBox 3}
    {side gap margin : ℕ} (L : PreselectedTransverseLanes mesh phase base keys bankOwners bankObstacle side gap margin)
    (key : ν ↪ τ) (source : ν → PeriodicMovieClip M movie) (hKey : ∀ p, key p ∈ keys)
    (window : EventInterval) (slack : ℕ) (hCountPos : 0 < Fintype.card ν)
    (hTime : Fintype.card ν * E.slot ≤ window.width) (hPeriod : (M : ℕ) ∣ window.width)
    (hSide : E.rawBound + (M : ℕ) + 2 * slack ≤ side) (hSlack : gap ≤ slack)
    (hEnds : ∀ p, (source p).start + ((source p).width : ℤ) ≤ window.lower ∧
      (source p).start + ((source p).width : ℤ) ≡ window.lower [ZMOD (M : ℤ)])
    (hRod : ∀ p, StationaryUnaryRod base (source p) E.rodMinimum E.rawBound E.clearance)
    (hSolid : ∀ p j, (source p).footprint.lower j < (source p).footprint.upper j)
    (hWidths : ∀ p j, j ≠ (source p).normal →
      ((max E.transverse E.minimumPort : ℕ) : ℤ) ≤ (source p).footprint.upper j - (source p).footprint.lower j)
    (hContact : ∀ p, let j := (source p).normal
      ((source p).footprint.lower j = base.lower j ∨ (source p).footprint.upper j = base.upper j) →
      ((E.phasePad + (M : ℕ) : ℕ) : ℤ) ≤ (source p).footprint.upper j - (source p).footprint.lower j)
    (hAvoid : ∀ p q, q ∈ keys → ∀ j, Disjoint (L.box (q, j)).finsetCells (source p).footprint.finsetCells)
    (hPair : Pairwise fun p q => (source p).footprint.SeparatedBy (source q).footprint (E.separation : ℤ))
    (hMargin : E.clearance ≤ margin) (hGap : G.sourceGap ≤ gap)
    (hSourceCount : Fintype.card ν ≤ sourceCount)
    (active : Finset ζ) (native : ζ → HalfOpenLatticeBox 3) (physical : Finset (Site 3))
    (hNativeCount : active.card ≤ nativeCount)
    (hCoverage : ∀ q ∈ active, ∃ r ∈ bankOwners, (native q).IsNestedIn (bankObstacle r))
    (hClear : ∀ p q, q ∈ active → (source p).footprint.SeparatedBy (native q) (G.sourceGap : ℤ))
    (hRoom : ∀ j, (G.positiveRoom : ℤ) ≤ base.upper j - base.lower j)
    (hNest : ∀ q ∈ active, (native q).IsNestedIn base)
    (hSize : ∀ p ∈ active, ∀ j, (E.minimumPhysical : ℤ) ≤ (native p).upper j - (native p).lower j ∧
      (native p).upper j - (native p).lower j ≤ (physicalBound : ℤ))
    (hWalls : ∀ p ∈ active, ∀ j, ((native p).lower j = base.lower j ∨ (G.nativeGuard : ℤ) ≤ (native p).lower j - base.lower j) ∧
      ((native p).upper j = base.upper j ∨ (G.nativeGuard : ℤ) ≤ base.upper j - (native p).upper j))
    (hNativePair : (active : Set ζ).Pairwise fun p q => (native p).SeparatedBy (native q) (G.nativeGuard : ℤ))
    {scale : ℕ} (held : ArrayBoundary P movie scale)
    (hHeld : ∀ p ∈ held.carriers, held.height p ≤ (M : ℕ))
    (hRead : (active.biUnion fun p => (native p).finsetCells) = physical ∪ held.footprintSupport)
    (hDis : Disjoint physical held.footprintSupport)
    (hZero : finiteRegionCharge (deleteAxisPalette P movie) (base.finsetCells \ (physical ∪ held.footprintSupport)) = 0) :
    ∃ R : FixedRunParking M movie base (Finset.univ : Finset ν) source bankOwners bankObstacle gap margin,
    ∃ C : LiteralMovieChronology window.lower window.upper M, ∃ hCount : C.count = (Finset.univ : Finset ν).card,
    ∃ D : R.UnaryParkingConnectors (P := P) C hCount window.upper E.minWidth,
      0 < C.height ∧
      (∀ p, (R.parked p).footprint.IsNestedIn (L.box (key p, (source p).normal))) ∧
      (∀ p, R.shift p = (L.pullbackKeys Finset.univ key (fun q _ => hKey q)).sourceShift slack source p) ∧
      (∀ k < C.count, E.slot ≤ (C.cell k).width) ∧
      PositiveArrayStage base.finsetCells held held
        (extrudedRegion movie window.lower C.height physical ∪
          D.literalBridgeCells.filter (fun u => window.lower ≤ u movie ∧ u movie < window.upper))
        window.lower C.height := by
  obtain ⟨R, C, hCount, ⟨D⟩, hPark, hShift, hSlots⟩ := hTimed L key source hKey window window.upper slack E.rawBound
    hCountPos hTime hPeriod le_rfl (Int.ModEq.refl _) hSide hSlack hEnds (fun p => (hRod p).nested)
    hSolid (fun p j hj => ⟨(Int.ofNat_le.mpr (le_max_left _ _)).trans (hWidths p j hj), (hRod p).maxWidth j hj⟩)
    hAvoid
  have hWidth : C.height = window.width := Int.ofNat_inj.mp (C.height_cast.trans window.width_cast.symm)
  have hHeight : (M : ℕ) ≤ C.height := by
    rw [hWidth]
    exact hSlotM.trans (hSlot.trans ((Nat.le_mul_of_pos_left _ hCountPos).trans hTime))
  let R' := R.withNestedRegistry active native hCoverage
  let D' := D.withNestedRegistry active native hCoverage
  have hKeys : (Finset.univ : Finset ν).Nonempty := by
    apply Finset.card_pos.mp
    simpa only [Finset.card_univ] using hCountPos
  have hStage := hPositive R' C hCount D' phase active physical held hMargin hGap hKeys
    (Finset.card_univ.trans_le hSourceCount) hNativeCount (fun _ h => h)
    (fun p _ => hRod p) (fun p _ => hContact p)
    (fun p _ j hj => (Int.ofNat_le.mpr (le_max_right _ _)).trans (hWidths p j hj))
    (fun _ hp _ hq h => hPair h) (fun p _ q hq => hClear p q hq)
    (fun k hk => hSlot.trans (hSlots k hk)) hHeight hHeld hRoom hNest hSize hWalls hNativePair hRead hDis hZero
  exact ⟨R, C, hCount, D, M.pos.trans_le hHeight, hPark, hShift, hSlots, hStage⟩

end ContinuousRectangleTilings
