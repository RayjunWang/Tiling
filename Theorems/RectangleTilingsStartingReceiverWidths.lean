import Theorems.RectangleTilingsCompiledStartingReceiver
import Theorems.RectangleTilingsWideLandingChartWindows

/-! The starting free wrapper inherits its literal periodic-cell widths and far clearances. -/
set_option autoImplicit false
set_option maxHeartbeats 3000000
noncomputable section

namespace ContinuousRectangleTilings

theorem StartingColumnCollar.wrapperRemainder_widths_ge (C : StartingColumnCollar) (width : ℕ)
    (hF : ∀ j, width ≤ C.footprintWidth j) (hW : ∀ j, width ≤ C.collarWidth j)
    (hU : width ≤ C.extensionWidth 0) :
    ∀ k j, (width : ℤ) ≤ (C.wrapperRemainder k).upper j - (C.wrapperRemainder k).lower j := by
  intro k j
  have hk : k = 0 ∨ k = 1 := by omega
  have hj : j = 0 ∨ j = 1 ∨ j = 2 := by omega
  rcases hk with rfl | rfl <;> rcases hj with rfl | rfl | rfl
  all_goals simp [StartingColumnCollar.wrapperRemainder, openCornerRect, openCornerBox_width, Nat.cast_add]
  · exact hU
  · exact_mod_cast hF 1
  · exact_mod_cast hF 2
  · exact hU
  · exact hW 0
  · exact hW 1

/-- The extra starting wrapper is strictly behind the literal internal
plane and strictly away from the outward zero-axis wall. Thus it
preserves the required last-interval depth of the old native chart. -/
theorem StartingColumnCollar.freeWrapper_farCutMargins (C : StartingColumnCollar)
    (lo hi : Site 3) (z : ℤ) (depth : ℕ)
    (h0 : (C.footprintWidth 0 : ℤ) + C.extensionWidth 0 < hi 0)
    (h2 : (C.footprintWidth 2 : ℤ) + C.collarWidth 1 ≤ z)
    (hDepth : z + (depth : ℤ) ≤ hi 2) :
    let R := openCornerBox C.anchor C.reflected lo hi
    let W := C.freeWrapper
    (if C.reflected 0 then R.lower 0 < W.lower 0 else W.upper 0 < R.upper 0) ∧
      ∀ x, x = W.lower 2 ∨ x = W.upper 2 →
        if C.reflected 2 then (depth : ℤ) ≤ x - R.lower 2 else (depth : ℤ) ≤ R.upper 2 - x := by
  intro R W
  constructor
  · cases hs : C.reflected 0 <;> simp [R, W, StartingColumnCollar.freeWrapper, openCornerRect, openCornerBox, hs,
      Nat.cast_add] <;> omega
  · intro x hx
    cases hs : C.reflected 2 <;> simp [R, W, StartingColumnCollar.freeWrapper, openCornerRect, openCornerBox, hs,
      Nat.cast_add] at hx ⊢ <;> rcases hx with h | h <;> omega

end ContinuousRectangleTilings
