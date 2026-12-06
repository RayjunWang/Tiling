import Theorems.RectangleTilingsPrivateSpineGridEnds
import Theorems.RectangleTilingsSparseRegularEndpointCuts
import Theorems.RectangleTilingsNativeRegularEndpoints

/-! Actual regular-grid spine ends preserve every already regular private
column, including grids whose last interval absorbs a nonzero remainder. -/

set_option autoImplicit false
set_option maxHeartbeats 4400000
noncomputable section

namespace ContinuousRectangleTilings

theorem exists_regularCollectorEndpoints (B : HalfOpenLatticeBox 2) (C margin a : ℕ)
    (hC : 0 < C) (hMargin : 0 < margin)
    (hRoom : ((2 * margin + 4 * C + a : ℕ) : ℤ) ≤ B.upper 0 - B.lower 0) :
    ∃ l r : ℕ, l ≤ regularBoxWidth B 0 / C ∧ r ≤ regularBoxWidth B 0 / C ∧
      let left := regularIntervalCut (B.lower 0) (regularBoxWidth B 0) C l
      let right := regularIntervalCut (B.lower 0) (regularBoxWidth B 0) C r
      B.lower 0 + (margin : ℤ) ≤ left ∧ left ≤ B.lower 0 + (margin : ℤ) + 2 * (C : ℤ) ∧
      B.upper 0 - (margin : ℤ) - 2 * (C : ℤ) ≤ right ∧ right + (margin : ℤ) ≤ B.upper 0 ∧
      (a : ℤ) ≤ right - left ∧
      ∀ q : Site 2, HasRegularEndpoints B C (SparseDetours.square a q) →
      (B.lower 0 + (margin : ℤ) ≤ q 0 ∧ q 0 + (a : ℤ) + margin ≤ B.upper 0) →
      left ≤ q 0 ∧ q 0 + (a : ℤ) ≤ right := by
  have hNonneg : 0 ≤ B.upper 0 - B.lower 0 := (Int.natCast_nonneg _).trans hRoom
  have hCast : (regularBoxWidth B 0 : ℤ) = B.upper 0 - B.lower 0 := Int.toNat_of_nonneg hNonneg
  have hWidth : 2 * margin + 4 * C + a ≤ regularBoxWidth B 0 := by
    exact_mod_cast (hRoom.trans_eq hCast.symm)
  obtain ⟨l, r, hl, hr, hLeft, hLeftHigh, hRightLow, hRight, hFat, hKeepLeft, hKeepRight⟩ :=
    exists_regularSpineEnds (B.lower 0) (regularBoxWidth B 0) C margin a hC hMargin hWidth
  refine ⟨l, r, hl, hr, hLeft, hLeftHigh, ?_, ?_, hFat, ?_⟩
  · simpa only [hCast, add_sub_cancel] using hRightLow
  · rw [hCast] at hRight
    omega
  · intro q hGrid hBounds
    obtain ⟨lo, hlo, hi, hhi, hLo, hHi⟩ := hGrid 0
    change q 0 = regularIntervalCut (B.lower 0) (regularBoxWidth B 0) C lo at hLo
    change q 0 + (a : ℤ) = regularIntervalCut (B.lower 0) (regularBoxWidth B 0) C hi at hHi
    refine ⟨?_, ?_⟩
    · rw [hLo]
      exact hKeepLeft lo hlo (hLo ▸ hBounds.1)
    · rw [hHi]
      apply hKeepRight hi hhi
      rw [← hHi, hCast]
      omega

end ContinuousRectangleTilings
