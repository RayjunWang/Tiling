import Theorems.RectangleTilingsInsetPhaseCapGrid
import Theorems.RectangleTilingsPhaseCapExactGridReserve

/-! Actual native and continuing reservations retain the coalesced
near-wall cuts of the cap grid. -/

set_option autoImplicit false

namespace ContinuousRectangleTilings

theorem fullNative_mem_insetCapCuts {A B R : HalfOpenLatticeBox 2} (phase : Site 2) (mesh : ℕ)
    (hR : R.IsNestedIn A)
    (hNear : ∀ j, B.lower j - A.lower j < ((2 * mesh : ℕ) : ℤ) ∧ A.upper j - B.upper j < ((2 * mesh : ℕ) : ℤ))
    (hWidth : ∀ j, ((3 * mesh : ℕ) : ℤ) ≤ R.upper j - R.lower j)
    (hWall : ∀ j, (R.lower j = A.lower j ∨ ((3 * mesh : ℕ) : ℤ) ≤ R.lower j - A.lower j) ∧
      (R.upper j = A.upper j ∨ ((3 * mesh : ℕ) : ℤ) ≤ A.upper j - R.upper j))
    (hGrid : ∀ j, R.lower j ∈ wallTrimmedGridCuts (A.lower j) (A.upper j) (phase j) mesh ∧
      R.upper j ∈ wallTrimmedGridCuts (A.lower j) (A.upper j) (phase j) mesh) :
    ∀ j, R.lower j ∈ insetPhaseCapCuts A B phase mesh j ∧ R.upper j ∈ insetPhaseCapCuts A B phase mesh j := by
  intro j
  have hw := hWidth j
  have hIn := hR j
  constructor
  · apply mem_insetPhaseCapCuts_of_wall_or_margin A B phase mesh j _ (hNear j).1 (hNear j).2 (hGrid j).1
    exact (hWall j).1.imp_right (fun hl => Or.inr ⟨by omega, by omega⟩)
  · apply mem_insetPhaseCapCuts_of_wall_or_margin A B phase mesh j _ (hNear j).1 (hNear j).2 (hGrid j).2
    exact Or.inr ((hWall j).2.imp_right (fun hu => ⟨by omega, by omega⟩))

theorem activeContinuing_mem_insetCapCuts (A R : HalfOpenLatticeBox 3)
    (B : HalfOpenLatticeBox 2) (phase : Site 2) (mesh : ℕ) (hMesh : 0 < mesh) (own : Fin 3)
    (hActive : R.lower 0 ≤ A.lower 0 ∨ A.upper 0 ≤ R.upper 0)
    (hGuard : ∀ j ≠ own,
      A.lower j + ((3 * mesh : ℕ) : ℤ) ≤ R.lower j ∧ R.upper j + ((3 * mesh : ℕ) : ℤ) ≤ A.upper j)
    (hOrder : ∀ j, R.lower j ≤ R.upper j)
    (hNear : ∀ j : Fin 2, B.lower j - A.lower j.succ < ((2 * mesh : ℕ) : ℤ) ∧
      A.upper j.succ - B.upper j < ((2 * mesh : ℕ) : ℤ))
    (hGrid : ∀ j : Fin 2, R.lower j.succ ∈ wallTrimmedGridCuts (A.lower j.succ) (A.upper j.succ) (phase j) mesh ∧
      R.upper j.succ ∈ wallTrimmedGridCuts (A.lower j.succ) (A.upper j.succ) (phase j) mesh) :
    ∀ j : Fin 2, (tailLatticeBox R).lower j ∈ insetPhaseCapCuts (tailLatticeBox A) B phase mesh j ∧
      (tailLatticeBox R).upper j ∈ insetPhaseCapCuts (tailLatticeBox A) B phase mesh j := by
  have hOwn : own = 0 := by
    by_contra hn
    have ht := hGuard 0 (Ne.symm hn)
    have hc : (0 : ℤ) < ((3 * mesh : ℕ) : ℤ) := Int.natCast_pos.mpr (by omega)
    rcases hActive with h | h <;> omega
  subst own
  intro j
  have hh := hGuard j.succ j.succ_ne_zero
  have hw := hOrder j.succ
  constructor
  · apply mem_insetPhaseCapCuts_of_wall_or_margin (tailLatticeBox A) B phase mesh j _
      (hNear j).1 (hNear j).2 (hGrid j).1
    exact Or.inr (Or.inr ⟨hh.1, by
      change R.lower j.succ + ((3 * mesh : ℕ) : ℤ) ≤ A.upper j.succ
      omega⟩)
  · apply mem_insetPhaseCapCuts_of_wall_or_margin (tailLatticeBox A) B phase mesh j _
      (hNear j).1 (hNear j).2 (hGrid j).2
    exact Or.inr (Or.inr ⟨hh.1.trans hw, hh.2⟩)

end ContinuousRectangleTilings

