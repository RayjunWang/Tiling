import Theorems.RectangleTilingsWideLandingFarCuts

/-! The last native chart cut intervals are read directly from the actual landing. -/
set_option autoImplicit false
set_option maxHeartbeats 3300000
noncomputable section

namespace ContinuousRectangleTilings

open RectilinearNetworkSkeleton

/-- None of the old path pieces, upright columns, or widened rooms
uses the exterior x wall of its native enclosure. -/
theorem nativeLandingChart_strict_outward_x
    {I : Type} {T minSpan extra : ℕ} (mode : OpenCornerExteriorMode)
    (F R H : HalfOpenLatticeBox 3) (f L : Fin 3 → ℕ) (s : Fin 3 → Bool)
    (axis : I → Fin 3) (E : ∀ t, StackedPhysicalExit T minSpan extra F f L s (axis t))
    (far : I → Site 3) (wing : ℕ) (p : ℤ)
    (hHull : if s 0 then R.lower 0 < H.lower 0 else H.upper 0 < R.upper 0)
    (hOld : ∀ t, (nativeBentChartBoxes mode F f L s axis E far t).IsNestedIn H)
    (hLand : ∀ t, let land := nativeLandingRoom R T wing (far t) (s 2) p
      R.lower 0 < land.lower 0 ∧ land.upper 0 < R.upper 0) :
    ∀ t, let B := nativeLandingChartBoxes mode F R f L s axis E far wing p t
      if s 0 then R.lower 0 < B.lower 0 else B.upper 0 < R.upper 0 := by
  rintro (t | ⟨t, b⟩) B
  · have hb := hOld t 0
    change H.lower 0 ≤ B.lower 0 ∧ B.lower 0 ≤ B.upper 0 ∧ B.upper 0 ≤ H.upper 0 at hb
    cases hs : s 0 <;> simp only [hs, Bool.false_eq_true, if_false, if_true] at hHull ⊢ <;> omega
  · cases b
    · have hRoom := hOld (.inr (t, 3)) 0
      change H.lower 0 ≤ (placedGridRoom T (far t)).lower 0 ∧ _ ∧
        (placedGridRoom T (far t)).upper 0 ≤ H.upper 0 at hRoom
      have hT := Int.natCast_nonneg T
      cases hs : s 0 <;> simp [B, nativeLandingChartBoxes, nativeDeliveryColumn, HalfOpenLatticeBox.axisSlab,
        show (0 : Fin 3) ≠ 2 by decide, placedGridRoom, placedGridCore, hs] at hHull hRoom ⊢ <;> omega
    · have hl := hLand t
      cases s 0 <;> simp [B, nativeLandingChartBoxes] <;> first | exact hl.1 | exact hl.2

/-- For distinct actual wide-grid labels one unit of strict landing
separation is available. The fine labels remain private as well. -/
theorem wideLandingFamily_private {I : Type} (R : HalfOpenLatticeBox 3) (T enlargement : ℕ)
    (fine coarse : I → Site 3) (side : Bool) (p : ℤ)
    (hT : 0 < T) (hLabel : ∀ t j, j ≠ (2 : Fin 3) → fine t j = wideNativeFineLabel enlargement (coarse t j))
    (hInj : ∀ j ≠ (2 : Fin 3), Function.Injective fun t => coarse t j) :
    (∀ j ≠ (2 : Fin 3), Function.Injective fun t => fine t j) ∧
    (Pairwise fun t u => (nativeLandingRoom R T (wideNativeGridWing T enlargement) (fine t) side p).SeparatedBy
      (nativeLandingRoom R T (wideNativeGridWing T enlargement) (fine u) side p) 1) := by
  constructor
  · intro j hj t u he
    change fine t j = fine u j at he
    rw [hLabel t j hj, hLabel u j hj] at he
    apply hInj j hj
    unfold wideNativeFineLabel at he
    have hp : (8 * (enlargement : ℤ) + 1) ≠ 0 := by positivity
    exact mul_left_cancel₀ hp (add_right_cancel he)
  · intro t u hne
    have hWide := nativeLandingRoom_wideGrid_separated R R T enlargement (fine t) (fine u)
      (coarse t) (coarse u) side side p p 0 (by decide)
      (fun h => hne (hInj 0 (by decide) h)) (hLabel t 0 (by decide)) (hLabel u 0 (by decide))
    have h₀ : 0 < wideNativeGridScale T enlargement := hT.trans_le (wideNativeGridScale_ge T enlargement)
    exact hWide.lower_gap (by have h := Int.natCast_pos.mpr h₀; omega)

end ContinuousRectangleTilings
