import Theorems.RectangleTilingsOrientedUnaryParkingPlan
import Theorems.RectangleTilingsBilateralFixedRunParking

/-! Install the literal chronological connectors on destinations already
selected together for the two sides of the collector. -/

set_option autoImplicit false
set_option maxHeartbeats 3500000
noncomputable section

namespace ContinuousRectangleTilings.ProjectedArray.LiteralMoviePorts

open scoped Classical

theorem exists_uniform_orientedConnectors_of_fixedParking_earlyTransverse_four {P : Finset (Box 4)}
    (hP : TwoAxisCondition P) (M : ℕ+) (movie : Fin 4)
    (hM : ∀ X ∈ P, ∀ j, (X j : ℕ) ∣ (M : ℕ)) :
    ∃ transverse : ℕ, 0 < transverse ∧ ∀ minWidth slotNeed : ℕ,
    ∃ slot : ℕ, 0 < slot ∧ slotNeed ≤ slot ∧ (M : ℕ) ∣ slot ∧
    ∀ {κ : Type} {face : ℤ} {upper countBound : ℕ} {forward : Bool} {U : Finset (Site 4)}
      (T : LiteralMoviePorts M movie face upper countBound forward U)
      (A : HalfOpenLatticeBox 3) (J : Finset κ) (obstacle : κ → HalfOpenLatticeBox 3)
      (W : EventInterval) (arrival : ℤ) (gap margin : ℕ)
      (R : FixedRunParking M movie A (Finset.univ : Finset (Fin T.count))
        T.orientedParkingClip J obstacle gap margin),
    0 < T.count → W.lower = (if forward then face else -face) →
    T.count * slot ≤ W.width → (M : ℕ) ∣ W.width →
    W.upper ≤ arrival → W.upper ≡ arrival [ZMOD (M : ℤ)] →
    (∀ p j, j ≠ (T.orientedParkingClip p).normal →
      (transverse : ℤ) ≤ (T.orientedParkingClip p).footprint.upper j -
        (T.orientedParkingClip p).footprint.lower j) →
    ∃ plan : OrientedUnaryParkingPlan (P := P) T A J obstacle W arrival gap margin minWidth slotNeed,
      plan.parking = R := by
  obtain ⟨transverse, hTransverse, make⟩ := FixedRunParking.exists_unaryParkingConnectors hP movie
  refine ⟨transverse, hTransverse, ?_⟩
  intro minWidth slotNeed
  let need := max slotNeed (2 * (minWidth + (M : ℕ)))
  obtain ⟨slot, hSlot, hNeed, hSlotPeriod, chrono⟩ := exists_uniformUnaryParkingChronology M need
  have hSlotWidth : slotNeed ≤ slot := (le_max_left _ _).trans hNeed
  have hMinimum : 2 * (minWidth + (M : ℕ)) ≤ slot := (le_max_right _ _).trans hNeed
  refine ⟨slot, hSlot, hSlotWidth, hSlotPeriod, ?_⟩
  intro κ face upper countBound forward U T A J obstacle W arrival gap margin R
    hCount hFace hTime hPeriod hArrive hArrivePhase hWidths
  have hWPhase : W.upper ≡ W.lower [ZMOD (M : ℤ)] := by
    have hInt : (M : ℤ) ∣ (W.width : ℤ) := Int.natCast_dvd_natCast.mpr hPeriod
    rw [W.width_cast] at hInt
    exact (Int.modEq_iff_dvd.mpr hInt).symm
  have hFit : ((T.count * slot : ℕ) : ℤ) ≤ W.upper - W.lower := by
    rw [← W.width_cast]
    exact Int.ofNat_le.mpr hTime
  obtain ⟨C, hC, hCells, _⟩ := chrono T.count W.lower W.upper (Or.inl hCount) hFit hWPhase
  have hKeys : C.count = (Finset.univ : Finset (Fin T.count)).card := by simpa using hC
  have hEnd (p : Fin T.count) : (T.orientedParkingClip p).start +
      ((T.orientedParkingClip p).width : ℤ) = W.lower :=
    (T.orientedParkingClip_end p).trans hFace.symm
  obtain ⟨D⟩ := make M hM R C hKeys arrival minWidth
    (fun p _ => ⟨(hEnd p).le, (hEnd p).symm ▸ Int.ModEq.refl W.lower⟩)
    hArrive hArrivePhase (fun k hk => hMinimum.trans (hCells k hk))
    (fun p _ j hj => hWidths p j hj)
  exact ⟨⟨R, C, hKeys, D, fun k hk => hSlotWidth.trans (hCells k hk), hEnd⟩, rfl⟩

theorem exists_uniform_orientedConnectors_of_fixedParking_four {P : Finset (Box 4)}
    (hP : TwoAxisCondition P) (M : ℕ+) (movie : Fin 4)
    (hM : ∀ X ∈ P, ∀ j, (X j : ℕ) ∣ (M : ℕ)) (minWidth slotNeed : ℕ) :
    ∃ transverse slot : ℕ, 0 < transverse ∧ 0 < slot ∧ slotNeed ≤ slot ∧ (M : ℕ) ∣ slot ∧
    ∀ {κ : Type} {face : ℤ} {upper countBound : ℕ} {forward : Bool} {U : Finset (Site 4)}
      (T : LiteralMoviePorts M movie face upper countBound forward U)
      (A : HalfOpenLatticeBox 3) (J : Finset κ) (obstacle : κ → HalfOpenLatticeBox 3)
      (W : EventInterval) (arrival : ℤ) (gap margin : ℕ)
      (R : FixedRunParking M movie A (Finset.univ : Finset (Fin T.count))
        T.orientedParkingClip J obstacle gap margin),
    0 < T.count → W.lower = (if forward then face else -face) →
    T.count * slot ≤ W.width → (M : ℕ) ∣ W.width →
    W.upper ≤ arrival → W.upper ≡ arrival [ZMOD (M : ℤ)] →
    (∀ p j, j ≠ (T.orientedParkingClip p).normal →
      (transverse : ℤ) ≤ (T.orientedParkingClip p).footprint.upper j -
        (T.orientedParkingClip p).footprint.lower j) →
    ∃ plan : OrientedUnaryParkingPlan (P := P) T A J obstacle W arrival gap margin minWidth slotNeed,
      plan.parking = R := by
  obtain ⟨transverse, hTransverse, build⟩ := exists_uniform_orientedConnectors_of_fixedParking_earlyTransverse_four hP M movie hM
  obtain ⟨slot, hSlot, hNeed, hPeriod, build⟩ := build minWidth slotNeed
  exact ⟨transverse, slot, hTransverse, hSlot, hNeed, hPeriod, build⟩

end ContinuousRectangleTilings.ProjectedArray.LiteralMoviePorts
