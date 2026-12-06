import Theorems.RectangleTilingsUniformFatOuterCapCover

/-! A sufficiently fat auxiliary cap palette with exactly the original period ideal. -/

set_option autoImplicit false
set_option maxHeartbeats 2150000
noncomputable section

namespace ContinuousRectangleTilings

open ProjectedArray

theorem exists_fatOuterCapPalette (M : ℕ+) (width : ℕ) :
    ∃ (Q : Finset (Box 3)) (N : ℕ+),
      TwoAxisCondition Q ∧ (M : ℕ) ∣ (N : ℕ) ∧
      (∀ R ∈ Q, ∀ j, (R j : ℕ) ∣ (N : ℕ)) ∧
      (∀ R ∈ Q, ∃ j : Fin 3, (M : ℕ) ∣ (R j : ℕ)) ∧
      (∀ R ∈ Q, ∀ j, width ≤ (R j : ℕ)) ∧
      rectangleChargeIdeal Q = rectangleChargeIdeal (periodPalette M) := by
  obtain ⟨c, d, _, hcd, _, _, hc, hd, _, _, _⟩ := exists_auxiliaryBarScales M width
  let a : ℕ+ := ⟨width + 1, Nat.succ_pos _⟩
  let b : ℕ+ := ⟨(a : ℕ) + 1, Nat.succ_pos _⟩
  let Q := thickAuxiliaryPalette M c d a
  let N : ℕ+ := (M * a) * b * c * d
  have hWidth : width ≤ (M : ℕ) * (a : ℕ) := by
    have hm := Nat.mul_le_mul_right (a : ℕ) M.pos
    rw [Nat.one_mul] at hm
    exact (Nat.le_succ width).trans hm
  have hShape (R : Box 3) (hR : R ∈ Q) := thickAuxiliaryPalette_shape M c d a hR
  refine ⟨Q, N, thickAuxiliaryPalette_twoAxisCondition M c d a hcd, ?_, ?_, ?_, ?_,
    thickAuxiliaryPalette_chargeIdeal M c d a hcd⟩
  · change (M : ℕ) ∣ (M : ℕ) * (a : ℕ) * (b : ℕ) * (c : ℕ) * (d : ℕ)
    refine ⟨(a : ℕ) * (b : ℕ) * (c : ℕ) * (d : ℕ), ?_⟩
    ring
  · intro R hR j
    change R ∈ auxiliaryBarPalette (M * a) c d ∪ auxiliaryBarPalette (M * b) c d at hR
    rcases Finset.mem_union.mp hR with ha | hb
    · apply (auxiliaryBar_commonPeriod (M * a) c d ha j).trans
      refine ⟨(b : ℕ), ?_⟩
      change (M : ℕ) * (a : ℕ) * (b : ℕ) * (c : ℕ) * (d : ℕ) =
        (M : ℕ) * (a : ℕ) * (c : ℕ) * (d : ℕ) * (b : ℕ)
      ring
    · apply (auxiliaryBar_commonPeriod (M * b) c d hb j).trans
      refine ⟨(a : ℕ), ?_⟩
      change (M : ℕ) * (a : ℕ) * (b : ℕ) * (c : ℕ) * (d : ℕ) =
        (M : ℕ) * (b : ℕ) * (c : ℕ) * (d : ℕ) * (a : ℕ)
      ring
  · intro R hR
    obtain ⟨j, hj, _, _⟩ := hShape R hR
    exact ⟨j, hj⟩
  · intro R hR j
    obtain ⟨k, _, hk, ht⟩ := hShape R hR
    by_cases he : j = k
    · exact he.symm ▸ hWidth.trans hk
    · rcases ht j he with h | h
      · rw [h]
        exact hc
      · rw [h]
        exact hd

end ContinuousRectangleTilings
