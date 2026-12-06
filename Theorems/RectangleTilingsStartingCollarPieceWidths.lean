import Theorems.RectangleTilingsStartingCollarStage
import Theorems.RectangleTilingsStartingCollarProjectedWrapper

/-! A single width lower bound suffices for every positive collar piece. -/
set_option autoImplicit false
set_option maxHeartbeats 3000000
noncomputable section

namespace ContinuousRectangleTilings.StartingColumnCollar

theorem positivePiece_widths (C : StartingColumnCollar) (minimum : ℕ)
    (hFoot : ∀ j, minimum ≤ C.footprintWidth j)
    (hCollar : ∀ k, minimum ≤ C.collarWidth k)
    (hExt : ∀ k, minimum ≤ C.extensionWidth k) :
    (∀ k j, (minimum : ℤ) ≤ (C.extension k).upper j - (C.extension k).lower j) ∧
    (∀ j, (minimum : ℤ) ≤ C.corner.upper j - C.corner.lower j) ∧
    (∀ k j, (minimum : ℤ) ≤ (C.wrapperRemainder k).upper j - (C.wrapperRemainder k).lower j) := by
  refine ⟨?_, ?_, ?_⟩
  · intro k j
    fin_cases k <;> fin_cases j <;>
      simp [extension, openCornerRect_width, Nat.cast_add] <;>
      first | exact hFoot _ | exact hCollar _ | exact hExt _
  · intro j
    fin_cases j <;>
      simp [corner, openCornerRect_width, Nat.cast_add] <;>
      first | exact hFoot _ | exact hCollar _
  · intro k j
    fin_cases k <;> fin_cases j <;>
      simp [wrapperRemainder, openCornerRect_width, Nat.cast_add] <;>
      first | exact hFoot _ | exact hCollar _ | exact hExt _

end ContinuousRectangleTilings.StartingColumnCollar
