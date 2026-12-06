import Theorems.RectangleTilingsProjectedRodExterior

/-! Bounded enlargement preserves contact sets and leaves specified
gaps between foreign carriers and native arenas. -/

set_option autoImplicit false

namespace ContinuousRectangleTilings

theorem HalfOpenLatticeBox.expanded_preserves_walls {d : ℕ}
    {A B E : HalfOpenLatticeBox d} {budget margin : ℤ}
    (hm : 0 ≤ margin) (hBA : B.IsNestedIn A) (hBE : B.IsNestedIn E) (hEA : E.IsNestedIn A)
    (hGrow : ∀ j, B.lower j - E.lower j < budget ∧ E.upper j - B.upper j < budget)
    (hWall : ∀ j, (B.lower j = A.lower j ∨ margin + budget ≤ B.lower j - A.lower j) ∧
      (B.upper j = A.upper j ∨ margin + budget ≤ A.upper j - B.upper j)) :
    ∀ j, ((E.lower j = A.lower j ↔ B.lower j = A.lower j) ∧
        (E.upper j = A.upper j ↔ B.upper j = A.upper j)) ∧
      (E.lower j = A.lower j ∨ margin < E.lower j - A.lower j) ∧
      (E.upper j = A.upper j ∨ margin < A.upper j - E.upper j) := by
  intro j
  have hInner := hBE j
  have hOuter := hEA j
  have hg := hGrow j
  obtain ⟨hLo, hHi⟩ := hWall j
  have hLower : (E.lower j = A.lower j ↔ B.lower j = A.lower j) ∧
      (E.lower j = A.lower j ∨ margin < E.lower j - A.lower j) := by
    rcases hLo with h | h
    · have he : E.lower j = A.lower j := by omega
      exact ⟨by simp only [he, h], Or.inl he⟩
    · have he : margin < E.lower j - A.lower j := by omega
      have hne : E.lower j ≠ A.lower j := by omega
      have hne' : B.lower j ≠ A.lower j := by omega
      exact ⟨by simp only [hne, hne'], Or.inr he⟩
  have hUpper : (E.upper j = A.upper j ↔ B.upper j = A.upper j) ∧
      (E.upper j = A.upper j ∨ margin < A.upper j - E.upper j) := by
    rcases hHi with h | h
    · have he : E.upper j = A.upper j := by omega
      exact ⟨by simp only [he, h], Or.inl he⟩
    · have he : margin < A.upper j - E.upper j := by omega
      have hne : E.upper j ≠ A.upper j := by omega
      have hne' : B.upper j ≠ A.upper j := by omega
      exact ⟨by simp only [hne, hne'], Or.inr he⟩
  exact ⟨⟨hLower.1, hUpper.1⟩, hLower.2, hUpper.2⟩

theorem HalfOpenLatticeBox.SeparatedBy.of_bounded_expansions {d : ℕ}
    {B C E F : HalfOpenLatticeBox d} {budgetB budgetC margin : ℤ}
    (h : B.SeparatedBy C (margin + budgetB + budgetC))
    (hB : ∀ j, B.lower j - E.lower j ≤ budgetB ∧ E.upper j - B.upper j ≤ budgetB)
    (hC : ∀ j, C.lower j - F.lower j ≤ budgetC ∧ F.upper j - C.upper j ≤ budgetC) :
    E.SeparatedBy F margin := by
  obtain ⟨j, hj⟩ := h
  have h₁ := hB j
  have h₂ := hC j
  refine ⟨j, ?_⟩
  rcases hj with hj | hj
  · exact Or.inl (by omega)
  · exact Or.inr (by omega)

theorem ProjectedRodExterior.NonspanningTwo.of_preserved_walls
    {A B E : HalfOpenLatticeBox 3} (h : NonspanningTwo A B) (hEA : E.IsNestedIn A)
    (hContacts : ∀ j, (E.lower j = A.lower j ↔ B.lower j = A.lower j) ∧
      (E.upper j = A.upper j ↔ B.upper j = A.upper j)) : NonspanningTwo A E := by
  obtain ⟨j, k, hjk, hj, hk⟩ := h
  have keep (i : Fin 3) (h : A.lower i < B.lower i ∨ B.upper i < A.upper i) :
      A.lower i < E.lower i ∨ E.upper i < A.upper i := by
    rcases h with h | h
    · exact Or.inl ((hEA i).1.lt_of_ne (fun he => h.ne ((hContacts i).1.mp he.symm).symm))
    · exact Or.inr ((hEA i).2.2.lt_of_ne (fun he => h.ne ((hContacts i).2.mp he)))
  exact ⟨j, k, hjk, keep j hj, keep k hk⟩

end ContinuousRectangleTilings
