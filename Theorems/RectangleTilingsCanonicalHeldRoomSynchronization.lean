import Theorems.RectangleTilingsProtectedFixedOutsideArrayMachine
import Theorems.RectangleTilingsCapInventoryPhases

/-! Canonical array synchronization preserves the exact placed atoms,
residue inventories and literal held-room slots.  Only heights change
by their individual period residues; carriers and anchors stay fixed.
-/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings.ProjectedArray
open scoped Classical

namespace ArrayBoundary
variable {P : Finset (Box 4)} {movie : Fin 4} {scale : ℕ}

theorem PhaseMatched.residueInventory_eq {A B : ArrayBoundary P movie scale} (M : ℕ+)
    (h : A.PhaseMatched M B) : A.residueInventory M = B.residueInventory M := by
  unfold residueInventory
  rw [h.1]
  apply Multiset.map_congr rfl
  intro p hp
  apply Atom.ext
  · rfl
  · rfl
  · exact h.2 p (h.1.symm ▸ hp)

theorem PhaseMatched.inputRoomSlots {A B : ArrayBoundary P movie scale} (M : ℕ+)
    (h : A.PhaseMatched M B) (room : HalfOpenLatticeBox 3) (width gap : ℕ)
    (hA : A.InputRoomSlots M room width gap) : B.InputRoomSlots M room width gap := by
  intro p hp k G hG
  have hpA : p ∈ A.carriers := h.1.symm ▸ hp
  have he : A.height p % (M : ℕ) = B.height p % (M : ℕ) := h.2 p hpA
  have hG' : G = arrayGridStrip room 0 width 0 ∨ G = arrayGridStrip room 1 width (A.height p % (M : ℕ) + 1) := by
    rw [he]
    exact hG
  exact hA p hpA k G hG'

theorem PhaseMatched.outputRoomSlots {A B : ArrayBoundary P movie scale} (M : ℕ+)
    (h : A.PhaseMatched M B) (room : HalfOpenLatticeBox 3) (width gap : ℕ)
    (hA : A.OutputRoomSlots M room width gap) : B.OutputRoomSlots M room width gap := by
  intro p hp k G hG
  have hpA : p ∈ A.carriers := h.1.symm ▸ hp
  have he : A.height p % (M : ℕ) = B.height p % (M : ℕ) := h.2 p hpA
  have hG' : G = arrayGridStrip room 0 width (A.height p % (M : ℕ) + 1) ∨ G = arrayGridStrip room 1 width 0 := by
    rw [he]
    exact hG
  exact hA p hpA k G hG'

end ArrayBoundary

namespace FixedOutsideArrayMachine
variable {P : Finset (Box 4)} {M : ℕ+} {movie : Fin 4} {scale : ℕ}
  {room : HalfOpenLatticeBox 3} {canonicalLeft canonicalRight : ArrayBoundary P movie scale}
  {start : ℤ} {height upper exportBound : ℕ}
  (X : FixedOutsideArrayMachine P M movie scale room canonicalLeft canonicalRight start height upper exportBound)

theorem synchronize_actualOuterBoundaries
    (left right middleInput middleOutput : ArrayBoundary P movie scale)
    (hLeft : left.PhaseMatched M canonicalLeft) (hRight : right.PhaseMatched M canonicalRight)
    (hMiddleInput : X.input.PhaseMatched M middleInput) (hMiddleOutput : middleOutput.PhaseMatched M X.output) :
    left.PhaseMatched M middleInput ∧ middleOutput.PhaseMatched M right ∧
      left.footprintSupport = middleInput.footprintSupport ∧
      middleOutput.footprintSupport = right.footprintSupport := by
  have hl := ArrayBoundary.phaseMatched_trans hLeft (ArrayBoundary.phaseMatched_trans X.input_join hMiddleInput)
  have hr := ArrayBoundary.phaseMatched_trans hMiddleOutput
    (ArrayBoundary.phaseMatched_trans X.output_join (ArrayBoundary.phaseMatched_symm hRight))
  exact ⟨hl, hr, hl.footprintSupport_eq, hr.footprintSupport_eq⟩

end FixedOutsideArrayMachine
end ContinuousRectangleTilings.ProjectedArray
