import Theorems.RectangleTilingsExactProtectedArrayMachine
import Theorems.RectangleTilingsMixedCapActualMachine

/-! Prescribe an endpoint cell for every possible event residue. -/

set_option autoImplicit false

namespace ContinuousRectangleTilings.ProjectedArray

abbrev MovieArraySlot (M : ℕ+) (events : ℕ) := Option (Fin events × Bool × Fin (M : ℕ))

/-- The cap and both orientations of every event have distinct slots.
The event can select its actual residue after its local cut is known. -/
theorem exists_arrayMachine_residueSlots (M : ℕ+) (events capHeight : ℕ) :
    ∃ n : ℕ, n = 1 + events * 2 * (M : ℕ) ∧
    ∃ cap : Fin n, ∃ row col : Fin n → Fin ((M : ℕ) + 1),
    ∃ event : (Fin events × Bool × Fin (M : ℕ)) ↪ Fin n,
      (row cap).val = capHeight % (M : ℕ) + 1 ∧ (col cap).val = 0 ∧
      (∀ p, event p ≠ cap) ∧
      (∀ p r, (row (event (p, false, r))).val = 0 ∧
        (col (event (p, false, r))).val = r.val + 1) ∧
      ∀ p r, (row (event (p, true, r))).val = r.val + 1 ∧
        (col (event (p, true, r))).val = 0 := by
  classical
  let n := Fintype.card (MovieArraySlot M events)
  let index := Fintype.equivFin (MovieArraySlot M events)
  let capResidue : Fin (M : ℕ) := ⟨capHeight % (M : ℕ), Nat.mod_lt _ M.pos⟩
  let row (tag : MovieArraySlot M events) : Fin ((M : ℕ) + 1) :=
    match tag with
    | none => capResidue.succ
    | some (_, false, _) => 0
    | some (_, true, r) => r.succ
  let col (tag : MovieArraySlot M events) : Fin ((M : ℕ) + 1) :=
    match tag with
    | none => 0
    | some (_, false, r) => r.succ
    | some (_, true, _) => 0
  let event : (Fin events × Bool × Fin (M : ℕ)) ↪ Fin n :=
    ⟨fun p => index (some p), fun _ _ h => Option.some.inj (index.injective h)⟩
  refine ⟨n, ?_, index none, row ∘ index.symm, col ∘ index.symm, event, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [n, Fintype.card_option, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
    ring
  · simp [row, capResidue]
  · simp [col]
  · intro p he
    exact Option.some_ne_none p (index.injective he)
  · intro p r
    simp [event, row, col]
  · intro p r
    simp [event, row, col]

/-- Periodic machine dimensions can be selected from geometry budgets
before any of the actual array carrier keys have been placed. -/
theorem exists_arrayMachine_periodicDimensions (M : ℕ+) (n sideFloor widthFloor margin : ℕ) :
    ∃ side width depth : ℕ,
      0 < side ∧ 0 < width ∧ 0 < depth ∧
      (M : ℕ) ∣ side ∧ (M : ℕ) ∣ width ∧ (M : ℕ) ∣ depth ∧
      sideFloor ≤ side ∧ widthFloor ≤ width ∧ widthFloor ≤ depth ∧
      2 * margin + side ≤ width ∧ 2 * margin + side + n * (side + margin) ≤ depth := by
  let side := (sideFloor + 1) * (M : ℕ)
  let width := (max widthFloor (2 * margin + side) + 1) * (M : ℕ)
  let depth := (max widthFloor (2 * margin + side + n * (side + margin)) + 1) * (M : ℕ)
  have hS : sideFloor + 1 ≤ side := by
    simpa [side] using Nat.mul_le_mul_left (sideFloor + 1) M.pos
  have hW : max widthFloor (2 * margin + side) + 1 ≤ width := by
    simpa [width] using Nat.mul_le_mul_left (max widthFloor (2 * margin + side) + 1) M.pos
  have hD : max widthFloor (2 * margin + side + n * (side + margin)) + 1 ≤ depth := by
    simpa [depth] using Nat.mul_le_mul_left (max widthFloor (2 * margin + side + n * (side + margin)) + 1) M.pos
  exact ⟨side, width, depth, by omega, by omega, by omega, dvd_mul_left _ _, dvd_mul_left _ _,
    dvd_mul_left _ _, by omega, (le_max_left _ _).trans (Nat.le_of_succ_le hW),
    (le_max_left _ _).trans (Nat.le_of_succ_le hD), (le_max_right _ _).trans (Nat.le_of_succ_le hW),
    (le_max_right _ _).trans (Nat.le_of_succ_le hD)⟩

end ContinuousRectangleTilings.ProjectedArray
