import Theorems.RectangleTilingsActualBankedCenterCatalogue

/-! Choose the full machine center clock after the true early export
counts, before any outside or machine port is physically revealed. -/

set_option autoImplicit false
set_option maxHeartbeats 6500000
noncomputable section

namespace ContinuousRectangleTilings

theorem ParkedCollectorCenterBudget.choose_complete_machineChronology
    {P : Finset (Box 4)} {M : ℕ+} {movie : Fin 4}
    {cutoff minimum capMinimum a oldBound pad physicalBound rawBound physicalCount sourceCount : ℕ}
    {kb oldFat oldClear : Fin 3 → ℕ}
    (B : ParkedCollectorCenterBudget P M movie cutoff minimum capMinimum a oldBound pad physicalBound rawBound
      physicalCount sourceCount kb oldFat oldClear)
    (H leftCount rightCount slot phaseFloor : ℕ) (hH : (M : ℕ) ∣ H) :
    ∃ middle collar center : ℕ,
      H ≤ middle ∧ (M : ℕ) ≤ collar ∧ (M : ℕ) ∣ collar ∧ (M : ℕ) ∣ middle ∧
      leftCount * slot ≤ collar ∧ rightCount * slot ≤ collar ∧
      ∀ start : ℤ, ∃ T : MachineRecodingTiming M start H middle collar center,
        ∃ C : LiteralMovieChronology T.left.upper T.right.lower M,
          let finish := start + ((H + middle + H : ℕ) : ℤ)
          C.count = 3 * (M : ℕ) ∧ C.height = center ∧
          start ≤ T.left.upper ∧ start ≡ T.left.upper [ZMOD (M : ℤ)] ∧
          -finish ≤ -T.right.lower ∧ -finish ≡ -T.right.lower [ZMOD (M : ℤ)] ∧
          ∀ k < C.count, max B.numerics.movieMinimum (max phaseFloor (minimum + (M : ℕ))) ≤ (C.cell k).width := by
  let need := max B.numerics.movieMinimum (max phaseFloor (minimum + (M : ℕ)))
  obtain ⟨middle, collar, center, hMid, hCollar, hCPeriod, hMPeriod, hSlotsL, hSlotsR, build⟩ :=
    exists_uniform_machineUnaryCollectorTiming M H leftCount rightCount slot need hH
  refine ⟨middle, collar, center, hMid, Nat.le_of_dvd hCollar hCPeriod, hCPeriod, hMPeriod, hSlotsL, hSlotsR, ?_⟩
  intro start
  obtain ⟨T, C, hCount, hSlots⟩ := build start
  have hLeft : T.left.upper - start = ((H + collar : ℕ) : ℤ) := by
    have hw := T.left.width_cast
    rw [T.left_width, T.left_lower] at hw
    push_cast
    omega
  have hRight : start + ((H + middle + H : ℕ) : ℤ) - T.right.lower = ((H + collar : ℕ) : ℤ) := by
    have hw := T.right.width_cast
    rw [T.right_width, T.right_upper] at hw
    push_cast at hw ⊢
    omega
  have hPer : (M : ℤ) ∣ ((H + collar : ℕ) : ℤ) := Int.natCast_dvd_natCast.mpr (dvd_add hH hCPeriod)
  have hHeight : C.height = center := by
    apply Int.ofNat_inj.mp
    rw [C.height_cast, T.right_lower]
    ring
  refine ⟨T, C, hCount, hHeight, ?_, ?_, ?_, ?_, hSlots⟩
  · have h := Int.natCast_nonneg (H + collar)
    omega
  · exact Int.modEq_iff_dvd.mpr (hLeft.symm ▸ hPer)
  · change -(start + ((H + middle + H : ℕ) : ℤ)) ≤ -T.right.lower
    have h := Int.natCast_nonneg (H + collar)
    omega
  · apply Int.modEq_iff_dvd.mpr
    change (M : ℤ) ∣ -T.right.lower - (-(start + ((H + middle + H : ℕ) : ℤ)))
    rw [show -T.right.lower - (-(start + ((H + middle + H : ℕ) : ℤ))) =
      start + ((H + middle + H : ℕ) : ℤ) - T.right.lower by ring, hRight]
    exact hPer

end ContinuousRectangleTilings
