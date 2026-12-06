import Theorems.RectangleTilingsFatFaceClearance

/-! Literal site exclusion implies a uniform projected separation bound. -/
set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings.HalfOpenLatticeBox

/-- All lattice sites in the sidewise expansion of a box. -/
def guardNeighborhood {d : ℕ} (S : HalfOpenLatticeBox d) (gap : ℤ) : HalfOpenLatticeBox d :=
  ⟨fun j => S.lower j - gap, fun j => S.upper j + gap⟩

theorem separatedBy_iff_disjoint_guardNeighborhood {d : ℕ} (B S : HalfOpenLatticeBox d)
    (gap : ℤ) (hg : 0 ≤ gap) (hB : ∀ j, B.lower j < B.upper j) (hS : ∀ j, S.lower j < S.upper j) :
    B.SeparatedBy S gap ↔ Disjoint B.cells (S.guardNeighborhood gap).cells := by
  constructor
  · rintro ⟨j, h | h⟩
    all_goals
      apply Set.disjoint_left.mpr
      intro x hx hy
      have hp := hx j
      have hq := hy j
      change S.lower j - gap ≤ x j ∧ x j < S.upper j + gap at hq
      omega
  · intro h
    have hR (j : Fin d) : (S.guardNeighborhood gap).lower j < (S.guardNeighborhood gap).upper j := by
      change S.lower j - gap < S.upper j + gap
      have hp := hS j
      omega
    obtain ⟨j, hj | hj⟩ := separatedBy_zero_of_cells_disjoint hB hR h
    · refine ⟨j, Or.inl ?_⟩
      change B.upper j + 0 ≤ S.lower j - gap at hj
      omega
    · refine ⟨j, Or.inr ?_⟩
      change S.upper j + gap + 0 ≤ B.lower j at hj
      omega

theorem separatedBy_of_avoids_guardNeighborhood {d : ℕ} (B S : HalfOpenLatticeBox d)
    (arena : Finset (Site d)) (gap : ℤ) (hg : 0 ≤ gap)
    (hB : ∀ j, B.lower j < B.upper j) (hS : ∀ j, S.lower j < S.upper j)
    (hInside : B.finsetCells ⊆ arena)
    (hClear : Disjoint arena (S.guardNeighborhood gap).finsetCells) :
    B.SeparatedBy S gap := by
  apply (separatedBy_iff_disjoint_guardNeighborhood B S gap hg hB hS).mpr
  exact Set.disjoint_left.mpr fun x hx hs => Finset.disjoint_left.mp hClear
    (hInside ((B.mem_finsetCells_iff x).mpr hx)) (((S.guardNeighborhood gap).mem_finsetCells_iff x).mpr hs)

end ContinuousRectangleTilings.HalfOpenLatticeBox
