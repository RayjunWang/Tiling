import Theorems.RectangleTilingsPaddedWideGuardAssembly

/-! The early literal aperture is selected independently of the late chart sizes. -/
set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

/-- First choose the fine native mesh and the required physical
footprint aperture. After arbitrarily many late inequalities have
been combined into a lower bound, choose the coarse enlargement
without changing those native source requirements. -/
theorem exists_eventNativeMeshes (M period : ℕ+) (hPeriod : (M : ℕ) ∣ (period : ℕ))
    (baseFat basePad baseOpening : ℕ) :
    ∃ aperture pad T opening : ℕ, 2 ≤ aperture ∧ baseFat ≤ aperture ∧ basePad ≤ pad ∧
      aperture ≤ pad ∧ pad ≤ T ∧ (period : ℕ) ∣ T ∧ (M : ℕ) ∣ T ∧
      baseOpening ≤ opening ∧ 14 * T + 3 * pad ≤ opening ∧
      ∀ requested : ℕ, ∃ e : ℕ,
        requested ≤ wideNativeGridScale T e ∧ requested ≤ wideNativeGridWing T e ∧
        (period : ℕ) ∣ wideNativeGridScale T e ∧ (period : ℕ) ∣ wideNativeGridWing T e ∧
        (M : ℕ) ∣ wideNativeGridScale T e ∧ (M : ℕ) ∣ wideNativeGridWing T e := by
  let aperture := max 2 baseFat
  let pad := max aperture basePad
  let T := (period : ℕ) * pad
  let opening := max baseOpening (14 * T + 3 * pad)
  have hA : 2 ≤ aperture := le_max_left _ _
  have hP : 2 ≤ pad := hA.trans (le_max_left _ _)
  have hT : pad ≤ T := by
    have hOne : 1 ≤ (period : ℕ) := period.pos
    simpa only [one_mul] using Nat.mul_le_mul_right pad hOne
  have hPT : (period : ℕ) ∣ T := dvd_mul_right _ _
  refine ⟨aperture, pad, T, opening, hA, le_max_right _ _, le_max_right _ _, le_max_left _ _, hT,
    hPT, hPeriod.trans hPT, le_max_left _ _, le_max_right _ _, ?_⟩
  intro requested
  let e := requested
  have hOne : 1 ≤ T := (by omega : 1 ≤ pad).trans hT
  have hGrid : requested ≤ wideNativeGridScale T e := by
    have hLo : requested ≤ 8 * e + 1 := by dsimp only [e]; omega
    exact hLo.trans (by
      simpa only [wideNativeGridScale, mul_one] using Nat.mul_le_mul_left (8 * e + 1) hOne)
  have hWing : requested ≤ wideNativeGridWing T e := by
    have hLo : requested ≤ 4 * e := by dsimp only [e]; omega
    exact hLo.trans (by
      simpa only [wideNativeGridWing, mul_one] using Nat.mul_le_mul_left (4 * e) hOne)
  have hpGrid := wideNativeGridScale_period e hPT
  have hpWing := wideNativeGridWing_period e hPT
  exact ⟨e, hGrid, hWing, hpGrid, hpWing, hPeriod.trans hpGrid, hPeriod.trans hpWing⟩

end ContinuousRectangleTilings
