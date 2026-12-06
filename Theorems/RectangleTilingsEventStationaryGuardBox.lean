import Theorems.RectangleTilingsGuardNeighborhood

/-! A geometric stationary exclusion can extend past its positive enclosure. -/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings.HalfOpenLatticeBox

variable {d : ℕ} (B X : HalfOpenLatticeBox d)

/-- The part of the expanded obstacle lying within the ambient box. -/
def clippedGuard (gap : ℕ) : HalfOpenLatticeBox d where
  lower j := max (B.lower j) (X.lower j - (gap : ℤ))
  upper j := min (B.upper j) (X.upper j + (gap : ℤ))

theorem clippedGuard_nested (gap : ℕ) (hX : X.IsNestedIn B) :
    X.IsNestedIn (B.clippedGuard X gap) ∧ (B.clippedGuard X gap).IsNestedIn B := by
  constructor
  · intro j
    exact ⟨max_le (hX j).1 (by have h := Int.natCast_nonneg gap; omega),
      (hX j).2.1, le_min (hX j).2.2 (by have h := Int.natCast_nonneg gap; omega)⟩
  · intro j
    have hl : (B.clippedGuard X gap).lower j ≤ X.lower j :=
      max_le (hX j).1 (by have h := Int.natCast_nonneg gap; omega)
    have hu : X.upper j ≤ (B.clippedGuard X gap).upper j :=
      le_min (hX j).2.2 (by have h := Int.natCast_nonneg gap; omega)
    exact ⟨le_max_left _ _, hl.trans ((hX j).2.1.trans hu), min_le_left _ _⟩

theorem clippedGuard_under_expansion (gap : ℕ) (j : Fin d) :
    X.lower j - (B.clippedGuard X gap).lower j ≤ (gap : ℤ) ∧
    (B.clippedGuard X gap).upper j - X.upper j ≤ (gap : ℤ) := by
  have hl : X.lower j - (gap : ℤ) ≤ (B.clippedGuard X gap).lower j := le_max_right _ _
  have hu : (B.clippedGuard X gap).upper j ≤ X.upper j + (gap : ℤ) := min_le_right _ _
  exact ⟨by omega, by omega⟩

theorem separatedBy_clippedGuard (gap : ℕ) {S : HalfOpenLatticeBox d} {g : ℤ}
    (h : S.SeparatedBy X (g + (gap : ℤ))) : S.SeparatedBy (B.clippedGuard X gap) g := by
  obtain ⟨j, hj | hj⟩ := h
  · have hw := (B.clippedGuard_under_expansion X gap j).1
    exact ⟨j, Or.inl (by omega)⟩
  · have hw := (B.clippedGuard_under_expansion X gap j).2
    exact ⟨j, Or.inr (by omega)⟩

theorem separatedBy_of_disjoint_clippedGuard (gap : ℕ) {S : HalfOpenLatticeBox d}
    (hS : S.finsetCells ⊆ B.finsetCells) (hPosS : ∀ j, S.lower j < S.upper j)
    (hPosX : ∀ j, X.lower j < X.upper j)
    (hDis : Disjoint S.finsetCells (B.clippedGuard X gap).finsetCells) :
    S.SeparatedBy X (gap : ℤ) := by
  apply (separatedBy_iff_disjoint_guardNeighborhood S X (gap : ℤ)
    (Int.natCast_nonneg gap) hPosS hPosX).mpr
  apply Set.disjoint_left.mpr
  intro u hu hv
  have hCell := (S.mem_finsetCells_iff u).mpr hu
  have hIn := (B.mem_finsetCells_iff u).mp (hS hCell)
  apply Finset.disjoint_left.mp hDis hCell
  apply ((B.clippedGuard X gap).mem_finsetCells_iff u).mpr
  intro j
  exact ⟨max_le (hIn j).1 (hv j).1, lt_min (hIn j).2 (hv j).2⟩

theorem disjoint_clippedGuard_of_separated (gap : ℕ) {S : HalfOpenLatticeBox d}
    (h : S.SeparatedBy X (gap : ℤ)) :
    Disjoint S.finsetCells (B.clippedGuard X gap).finsetCells := by
  have hDis : S.SeparatedBy (B.clippedGuard X gap) 0 := by
    apply B.separatedBy_clippedGuard X gap
    rwa [zero_add]
  exact hDis.disjoint_finsetCells (by decide)

theorem clippedGuard_in_receiverHalo (gap : ℕ) {R : HalfOpenLatticeBox d}
    (hXR : X.IsNestedIn R) :
    (B.clippedGuard X gap).finsetCells ⊆ (R.guardNeighborhood (gap : ℤ)).finsetCells := by
  intro u hu
  apply ((R.guardNeighborhood (gap : ℤ)).mem_finsetCells_iff u).mpr
  intro j
  have hs := ((B.clippedGuard X gap).mem_finsetCells_iff u).mp hu j
  have hn := hXR j
  have hLower : X.lower j - (gap : ℤ) ≤ (B.clippedGuard X gap).lower j := le_max_right _ _
  have hUpper : (B.clippedGuard X gap).upper j ≤ X.upper j + (gap : ℤ) := min_le_right _ _
  change R.lower j - (gap : ℤ) ≤ u j ∧ u j < R.upper j + (gap : ℤ)
  exact ⟨by omega, by omega⟩

end ContinuousRectangleTilings.HalfOpenLatticeBox
