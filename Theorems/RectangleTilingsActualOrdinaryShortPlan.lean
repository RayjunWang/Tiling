import Theorems.RectangleTilingsActualBankStockAtlas
import Theorems.RectangleTilingsActualCapStartupContracts
import Theorems.RectangleTilingsCompleteInwardOrdinaryCell

/-! Ordinary outlets use the exact same timed bank compiler as the cap.
Their common literal face simply specializes its mixed-time input. -/
set_option autoImplicit false
set_option maxHeartbeats 8100000
noncomputable section

namespace ContinuousRectangleTilings

open ProjectedArray
open scoped Classical

theorem ActualCapTimedBankCompiler.short_ordinaryPlan_withInset
    {P : Finset (Box 4)} {M : ℕ+} {movie : Fin 4} {terminal slot transverse slotNeed : ℕ}
    (build : ActualCapTimedBankCompiler P M movie terminal slot transverse) (hSlotNeed : slotNeed ≤ slot)
    {κ τ : Type} {mesh : ℕ+} {phase : Site 3} {A : HalfOpenLatticeBox 3} {I : Finset τ} {J : Finset κ}
    {O : κ → HalfOpenLatticeBox 3} {side gap margin : ℕ}
    (L : PreselectedTransverseLanes mesh phase A I J O side gap margin)
    {face : ℤ} {upper countBound : ℕ} {forward : Bool} {U : Finset (Site 4)}
    (T : LiteralMoviePorts M movie face upper countBound forward U)
    {lo hi : ℤ} {C : LiteralMovieChronology lo hi M} {ports : ℕ}
    (address : Fin C.count × Fin ports ↪ τ) (k : Fin C.count)
    (hCount : T.count ≤ ports)
    (hKey : ∀ p : Fin T.count, address (k, p.castLE hCount) ∈ I)
    (park : EventInterval) (slack : ℕ)
    (hSome : 0 < T.count) (hTime : T.count * slot ≤ park.width)
    (hFace : park.lower = if forward then face else -face) (hPeriod : (M : ℕ) ∣ park.width)
    (hSide : upper + (M : ℕ) + 2 * slack ≤ side) (hGap : gap ≤ slack)
    (hNest : ∀ p, (T.orientedParkingClip p).footprint.IsNestedIn A)
    (hWide : ∀ p j, j ≠ (T.orientedParkingClip p).normal →
      (transverse : ℤ) ≤ (T.orientedParkingClip p).footprint.upper j - (T.orientedParkingClip p).footprint.lower j)
    (hAway : ∀ p q, q ∈ I → ∀ n, Disjoint (L.box (q, n)).finsetCells (T.orientedParkingClip p).footprint.finsetCells) :
    ∃ plan : T.OrientedUnaryParkingPlan (P := P) A J O park park.upper gap margin terminal slotNeed,
      (∀ p : Fin T.count, (plan.parking.parked p).footprint.IsNestedIn
        (L.box (address (k, p.castLE hCount), (T.orientedParkingClip p).normal))) ∧
      (∀ p : Fin T.count, (plan.parking.parked p).BankInset
        (L.box (address (k, p.castLE hCount), (plan.parking.parked p).normal)) slack) := by
  let key : Fin T.count ↪ τ :=
    ⟨fun p => address (k, p.castLE hCount), fun p q h =>
      Fin.ext (congrArg (fun s : Fin C.count × Fin ports => s.2.val) (address.injective h))⟩
  have hEnd (p : Fin T.count) : (T.orientedParkingClip p).start + ((T.orientedParkingClip p).width : ℤ) = park.lower :=
    (T.orientedParkingClip_end p).trans hFace.symm
  have hPhase (p : Fin T.count) :
      (T.orientedParkingClip p).start + ((T.orientedParkingClip p).width : ℤ) ≤ park.lower ∧
      (T.orientedParkingClip p).start + ((T.orientedParkingClip p).width : ℤ) ≡ park.lower [ZMOD (M : ℤ)] := by
    rw [hEnd p]
    exact ⟨le_rfl, Int.ModEq.refl _⟩
  obtain ⟨F, N, hN, ⟨steps⟩, hDest, hShift, hWidth⟩ := build L key T.orientedParkingClip hKey park park.upper slack upper
    (by simpa only [Fintype.card_fin] using hSome) (by simpa only [Fintype.card_fin] using hTime) hPeriod
    le_rfl (Int.ModEq.refl _) hSide hGap hPhase hNest T.orientedParkingClip_positive
    (fun p j hj => ⟨hWide p j hj, (T.orientedParkingClip_transverse p j hj).2⟩) hAway
  refine ⟨⟨F, N, hN, steps, fun i hi => hSlotNeed.trans (hWidth i hi), hEnd⟩, hDest, ?_⟩
  exact L.parked_transverseInset_of_selected_shift key T.orientedParkingClip hKey F slack upper hSide hNest
    (fun p j hj => (T.orientedParkingClip_transverse p j hj).2) hShift

theorem ActualCapTimedBankCompiler.short_ordinaryPlan
    {P : Finset (Box 4)} {M : ℕ+} {movie : Fin 4} {terminal slot transverse slotNeed : ℕ}
    (build : ActualCapTimedBankCompiler P M movie terminal slot transverse) (hSlotNeed : slotNeed ≤ slot)
    {κ τ : Type} {mesh : ℕ+} {phase : Site 3} {A : HalfOpenLatticeBox 3} {I : Finset τ} {J : Finset κ}
    {O : κ → HalfOpenLatticeBox 3} {side gap margin : ℕ}
    (L : PreselectedTransverseLanes mesh phase A I J O side gap margin)
    {face : ℤ} {upper countBound : ℕ} {forward : Bool} {U : Finset (Site 4)}
    (T : LiteralMoviePorts M movie face upper countBound forward U)
    {lo hi : ℤ} {C : LiteralMovieChronology lo hi M} {ports : ℕ}
    (address : Fin C.count × Fin ports ↪ τ) (k : Fin C.count)
    (hCount : T.count ≤ ports)
    (hKey : ∀ p : Fin T.count, address (k, p.castLE hCount) ∈ I)
    (park : EventInterval) (slack : ℕ)
    (hSome : 0 < T.count) (hTime : T.count * slot ≤ park.width)
    (hFace : park.lower = if forward then face else -face) (hPeriod : (M : ℕ) ∣ park.width)
    (hSide : upper + (M : ℕ) + 2 * slack ≤ side) (hGap : gap ≤ slack)
    (hNest : ∀ p, (T.orientedParkingClip p).footprint.IsNestedIn A)
    (hWide : ∀ p j, j ≠ (T.orientedParkingClip p).normal →
      (transverse : ℤ) ≤ (T.orientedParkingClip p).footprint.upper j - (T.orientedParkingClip p).footprint.lower j)
    (hAway : ∀ p q, q ∈ I → ∀ n, Disjoint (L.box (q, n)).finsetCells (T.orientedParkingClip p).footprint.finsetCells) :
    ∃ plan : T.OrientedUnaryParkingPlan (P := P) A J O park park.upper gap margin terminal slotNeed,
      ∀ p : Fin T.count, (plan.parking.parked p).footprint.IsNestedIn
        (L.box (address (k, p.castLE hCount), (T.orientedParkingClip p).normal)) := by
  obtain ⟨plan, hPark, _⟩ := build.short_ordinaryPlan_withInset hSlotNeed L T address k hCount hKey
    park slack hSome hTime hFace hPeriod hSide hGap hNest hWide hAway
  exact ⟨plan, hPark⟩

end ContinuousRectangleTilings
