import Theorems.RectangleTilingsRealizedInsetCapGridRelays
import Theorems.RectangleTilingsBilateralInsetCapPartition

/-! Place both inward cap bands near their own literal cuts. The entire
turn, lead and outgoing collar fit before the opposite band. -/

set_option autoImplicit false
set_option maxHeartbeats 1700000
noncomputable section

namespace ContinuousRectangleTilings

theorem exists_bilateralCapBandIntervals (M : ℕ+) (lo hi : ℤ)
    (columnMin bandBudget middleGap : ℕ) (hPhase : hi ≡ lo [ZMOD (M : ℤ)])
    (hRoom : ((2 * ((M : ℕ) * (columnMin + bandBudget)) + middleGap : ℕ) : ℤ) ≤ hi - lo) :
    ∃ L U : EventInterval,
      lo + (columnMin : ℤ) ≤ L.lower ∧ L.lower ≡ lo [ZMOD (M : ℤ)] ∧
      U.upper + (columnMin : ℤ) ≤ hi ∧ U.lower ≡ hi [ZMOD (M : ℤ)] ∧
      (bandBudget : ℤ) ≤ L.upper - L.lower ∧ (bandBudget : ℤ) ≤ U.upper - U.lower ∧
      L.upper + (middleGap : ℤ) ≤ U.lower ∧
      L.upper - lo = ((M : ℕ) * (columnMin + bandBudget) : ℕ) ∧
      hi - U.lower = ((M : ℕ) * (columnMin + bandBudget) : ℕ) := by
  let c := ((M : ℕ) * columnMin : ℕ)
  let b := ((M : ℕ) * bandBudget : ℕ)
  have hc : columnMin ≤ c := Nat.le_mul_of_pos_left _ M.pos
  have hb : bandBudget ≤ b := Nat.le_mul_of_pos_left _ M.pos
  have hcZ : (columnMin : ℤ) ≤ c := Int.ofNat_le.mpr hc
  have hbZ : (bandBudget : ℤ) ≤ b := Int.ofNat_le.mpr hb
  have hcz : (c : ℤ) ≡ 0 [ZMOD (M : ℤ)] :=
    Int.modEq_zero_iff_dvd.mpr (Int.natCast_dvd_natCast.mpr (dvd_mul_right _ _))
  have hbz : (b : ℤ) ≡ 0 [ZMOD (M : ℤ)] :=
    Int.modEq_zero_iff_dvd.mpr (Int.natCast_dvd_natCast.mpr (dvd_mul_right _ _))
  let L : EventInterval := ⟨lo + (c : ℤ), lo + (c : ℤ) + b, by omega⟩
  let U : EventInterval := ⟨hi - (c : ℤ) - b, hi - (c : ℤ), by omega⟩
  have hSplit : ((M : ℕ) * (columnMin + bandBudget) : ℕ) = c + b := Nat.mul_add _ _ _
  rw [hSplit] at hRoom ⊢
  push_cast at hRoom ⊢
  refine ⟨L, U, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp [L]
    omega
  · simpa only [L, add_zero] using (Int.ModEq.refl lo).add hcz
  · dsimp [U]
    omega
  · simpa only [U, sub_zero] using ((Int.ModEq.refl hi).sub hcz).sub hbz
  · dsimp [L]
    omega
  · dsimp [U]
    omega
  · dsimp [L, U]
    omega
  · dsimp [L]
    omega
  · dsimp [U]
    omega

end ContinuousRectangleTilings

