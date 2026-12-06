import Theorems.RectangleTilingsMachineRecodingTiming
import Theorems.RectangleTilingsUnaryParkingChronology

/-! The two recoding collars and the phase collector share the same
literal machine clock, even when one emitted family is empty. -/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

theorem exists_uniform_machineUnaryCollectorTiming (M : ℕ+) (H leftCount rightCount slot phaseNeed : ℕ)
    (hH : (M : ℕ) ∣ H) :
    ∃ middle collar center : ℕ,
      H ≤ middle ∧ 0 < collar ∧ (M : ℕ) ∣ collar ∧ (M : ℕ) ∣ middle ∧
      leftCount * slot ≤ collar ∧ rightCount * slot ≤ collar ∧
      ∀ start : ℤ, ∃ T : MachineRecodingTiming M start H middle collar center,
        ∃ C : LiteralMovieChronology T.left.upper T.right.lower M,
          C.count = 3 * (M : ℕ) ∧ ∀ k < C.count, phaseNeed ≤ (C.cell k).width := by
  obtain ⟨phaseSlot, _, hPhaseNeed, _, chooseChronology⟩ :=
    exists_uniformUnaryParkingChronology M phaseNeed
  let budget := max (leftCount * slot) (rightCount * slot)
  obtain ⟨middle, collar, center, hMiddle, hCollar, hCollarPeriod, hBudget, _, hCenterPeriod,
    hCenter, hMiddlePeriod, chooseTiming⟩ :=
    exists_uniform_machineRecodingTiming M H 0 budget (3 * (M : ℕ) * phaseSlot) hH
  have hBudget' : budget ≤ collar := (Nat.le_add_left _ _).trans hBudget
  refine ⟨middle, collar, center, hMiddle, hCollar, hCollarPeriod, hMiddlePeriod,
    (le_max_left _ _).trans hBudget', (le_max_right _ _).trans hBudget', ?_⟩
  intro start
  obtain ⟨T⟩ := chooseTiming start
  have hDifference : T.right.lower - T.left.upper = (center : ℤ) := by rw [T.right_lower]; ring
  have hPhase : T.right.lower ≡ T.left.upper [ZMOD (M : ℤ)] := by
    apply Int.ModEq.symm
    apply Int.modEq_iff_dvd.mpr
    rw [hDifference]
    exact Int.natCast_dvd_natCast.mpr hCenterPeriod
  have hFit : (((3 * (M : ℕ)) * phaseSlot : ℕ) : ℤ) ≤ T.right.lower - T.left.upper := by
    rw [hDifference]
    exact Int.ofNat_le.mpr hCenter
  obtain ⟨C, hCount, hSlots, _⟩ := chooseChronology (3 * (M : ℕ)) T.left.upper T.right.lower
    (Or.inl (Nat.mul_pos (by decide) M.pos)) hFit hPhase
  exact ⟨T, C, hCount, fun k hk => hPhaseNeed.trans (hSlots k hk)⟩

end ContinuousRectangleTilings
