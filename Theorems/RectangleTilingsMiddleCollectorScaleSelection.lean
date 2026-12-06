import Theorems.RectangleTilingsGroupedPhaseBudgets
import Theorems.RectangleTilingsUniformPhaseScaleFloors

/-! Choose one count-late grid for every target phase, with exact divisibility
by the already selected target cell sizes. Ambient room implies every literal
phase window is long enough; no endpoint position is guessed. -/

set_option autoImplicit false
noncomputable section
namespace ContinuousRectangleTilings
open scoped BigOperators

theorem exists_commonCollectorFine (M : ℕ+) (fineMinimum : ℕ)
    (cellSize : Fin 3 → ℕ) (hCell : ∀ axis, 0 < cellSize axis) :
    ∃ fine : ℕ+, fineMinimum ≤ (fine : ℕ) ∧ (M : ℕ) ∣ (fine : ℕ) ∧
      ∀ axis, cellSize axis ∣ (fine : ℕ) ∧ 4 * cellSize axis ≤ (fine : ℕ) := by
  let floor := max fineMinimum (4 * Finset.univ.sup cellSize)
  let product := (M : ℕ) * ∏ axis : Fin 3, cellSize axis
  have hProd : 0 < product := Nat.mul_pos M.pos (Finset.prod_pos (fun i _ => hCell i))
  let fine : ℕ+ := ⟨product * (floor + 1), Nat.mul_pos hProd (Nat.succ_pos _)⟩
  have hFloor : floor ≤ (fine : ℕ) :=
    (Nat.le_succ floor).trans (Nat.le_mul_of_pos_left (floor + 1) hProd)
  refine ⟨fine, (le_max_left _ _).trans hFloor, ?_, ?_⟩
  · exact (dvd_mul_right (M : ℕ) (∏ axis : Fin 3, cellSize axis)).trans
      (dvd_mul_right product (floor + 1))
  · intro axis
    have hDiv : cellSize axis ∣ ∏ j : Fin 3, cellSize j := Finset.dvd_prod_of_mem cellSize (Finset.mem_univ axis)
    have hProdDiv : cellSize axis ∣ product := hDiv.trans (dvd_mul_left _ _)
    refine ⟨hProdDiv.trans (dvd_mul_right product (floor + 1)), ?_⟩
    have hBound : cellSize axis ≤ Finset.univ.sup cellSize := Finset.le_sup (Finset.mem_univ axis)
    exact (Nat.mul_le_mul_left 4 hBound).trans ((le_max_right _ _).trans hFloor)

theorem exists_commonGroupedCollectorFine (M : ℕ+) (a oldBound frameBound fineMinimum : ℕ)
    (K oldFat oldClear fat clear : Fin 3 → ℕ)
    (budget : ∀ axis, GroupedPhaseBudget M a (K axis) (oldFat axis) (oldClear axis)
      (fat axis) (clear axis) oldBound frameBound) :
    ∃ fine : ℕ+, fineMinimum ≤ (fine : ℕ) ∧ (M : ℕ) ∣ (fine : ℕ) ∧
      ∀ axis, (budget axis).C ∣ (fine : ℕ) ∧ 4 * (budget axis).C ≤ (fine : ℕ) := by
  apply exists_commonCollectorFine M fineMinimum (fun axis => (budget axis).C)
  intro axis
  have h := (budget axis).coarse
  omega

theorem SelectedLiteralPhaseWindow.length_ge_of_ambient
    {M : ℕ+} {A : HalfOpenLatticeBox 3} {r : CollectorPhaseGroup M} {pad : ℕ}
    (W : SelectedLiteralPhaseWindow A r pad) (length : ℤ)
    (hRoom : 2 * ((pad : ℤ) + (M : ℤ)) + length ≤ A.upper r.1 - A.lower r.1) :
    length ≤ W.finish - W.start := by
  have hl := W.lowerDepth
  have hu := W.upperDepth
  push_cast at hl hu
  change A.upper r.1 - W.finish < (pad : ℤ) + (M : ℤ) at hu
  omega

end ContinuousRectangleTilings
