import Theorems.RectangleTilingsSelectedLiteralPhaseWindow

/-! The fixed-depth phase caps do not swallow any stationary rod.
The original positive wall gap pays for alignment inside the central
window even when a different rod is attached to an outer wall. -/

set_option autoImplicit false
set_option maxHeartbeats 2600000
noncomputable section

namespace ContinuousRectangleTilings.SelectedLiteralPhaseWindow

variable {M : ℕ+} {A : HalfOpenLatticeBox 3} {r : CollectorPhaseGroup M} {pad : ℕ}

theorem stationary_alignment_ready (window : SelectedLiteralPhaseWindow A r pad)
    (B : HalfOpenLatticeBox 3) (reach : ℕ) (hNest : B.IsNestedIn A)
    (hWidth : ((pad + (M : ℕ) : ℕ) : ℤ) ≤ B.upper r.1 - B.lower r.1)
    (hWalls :
      (B.lower r.1 = A.lower r.1 ∨ ((pad + (M : ℕ) + reach : ℕ) : ℤ) ≤ B.lower r.1 - A.lower r.1) ∧
      (B.upper r.1 = A.upper r.1 ∨ ((pad + (M : ℕ) + reach : ℕ) : ℤ) ≤ A.upper r.1 - B.upper r.1)) :
    (B.lower r.1 < window.finish ∧ window.start < B.upper r.1) ∧
      (B.lower r.1 ≤ window.start ∨ (reach : ℤ) ≤ B.lower r.1 - window.start) ∧
      (window.finish ≤ B.upper r.1 ∨ (reach : ℤ) ≤ window.finish - B.upper r.1) := by
  have hLow := window.lowerDepth
  have hHigh : A.upper r.1 - window.finish < ((pad + (M : ℕ) : ℕ) : ℤ) := window.upperDepth
  have hStart := window.startInside
  have hFinish : window.finish ≤ A.upper r.1 := window.finishInside
  have hIn := hNest r.1
  push_cast at hWalls hWidth hLow hHigh
  refine ⟨⟨by omega, by omega⟩, ?_, ?_⟩
  · rcases hWalls.1 with he | h
    · exact Or.inl (he ▸ hStart)
    · exact Or.inr (by omega)
  · rcases hWalls.2 with he | h
    · exact Or.inl (he ▸ hFinish)
    · exact Or.inr (by omega)

end ContinuousRectangleTilings.SelectedLiteralPhaseWindow
