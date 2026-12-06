import Theorems.RectangleTilingsForeignIntervalPadding

/-! Absorb a narrow but positive normal gap before the late grid enclosure. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000

namespace ContinuousRectangleTilings

theorem TwoAxisCondition.exists_absorbForeignNormalGaps_four
    {P : Finset (Box 4)} (hP : TwoAxisCondition P) (M : ℕ+)
    (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)) :
    ∃ C : ℕ, ∀ (A B : HalfOpenLatticeBox 4) (axis : Fin 4) (margin : ℤ),
      0 < margin → B.IsNestedIn A →
      (∀ j ≠ axis, (C : ℤ) ≤ B.upper j - B.lower j) →
      (∃ p q : Fin 4, p ≠ q ∧ p ≠ axis ∧ q ≠ axis ∧
        (M : ℤ) ∣ B.upper p - B.lower p ∧ (M : ℤ) ∣ B.upper q - B.lower q) →
      (B.lower axis = A.lower axis ∨ (C : ℤ) ≤ B.lower axis - A.lower axis) →
      (B.upper axis = A.upper axis ∨ (C : ℤ) ≤ A.upper axis - B.upper axis) →
      ∃ E : HalfOpenLatticeBox 4, E.IsNestedIn A ∧ B.IsNestedIn E ∧
        (∀ j ≠ axis, E.lower j = B.lower j ∧ E.upper j = B.upper j) ∧
        (E.lower axis = A.lower axis ∨ margin ≤ E.lower axis - A.lower axis) ∧
        (E.upper axis = A.upper axis ∨ margin ≤ A.upper axis - E.upper axis) ∧
        (B.lower axis - E.lower axis < margin ∧ E.upper axis - B.upper axis < margin) ∧
        FiniteRegionTiling P (E.finsetCells \ B.finsetCells) := by
  obtain ⟨C, fill⟩ := hP.exists_exact_interval_padding_four M hM
  refine ⟨C, ?_⟩
  intro A B axis margin hPos hBA hWide hPeriods hLeft hRight
  let lo := if B.lower axis - A.lower axis < margin then A.lower axis else B.lower axis
  let hi := if A.upper axis - B.upper axis < margin then A.upper axis else B.upper axis
  let E := B.axisSlab axis lo hi
  have hLower : A.lower axis ≤ lo ∧ lo ≤ B.lower axis := by
    unfold lo
    split
    · exact ⟨le_rfl, (hBA axis).1⟩
    · exact ⟨(hBA axis).1, le_rfl⟩
  have hUpper : B.upper axis ≤ hi ∧ hi ≤ A.upper axis := by
    unfold hi
    split
    · exact ⟨(hBA axis).2.2, le_rfl⟩
    · exact ⟨le_rfl, (hBA axis).2.2⟩
  have hEA : E.IsNestedIn A := by
    intro j
    by_cases hj : j = axis
    · subst j
      simpa only [E, HalfOpenLatticeBox.axisSlab, Function.update_self] using
        And.intro hLower.1 (And.intro (hLower.2.trans ((hBA axis).2.1.trans hUpper.1)) hUpper.2)
    · simpa only [E, HalfOpenLatticeBox.axisSlab, Function.update_of_ne hj] using hBA j
  have hBE : B.IsNestedIn E := by
    intro j
    by_cases hj : j = axis
    · subst j
      simpa only [E, HalfOpenLatticeBox.axisSlab, Function.update_self] using
        And.intro hLower.2 (And.intro (hBA axis).2.1 hUpper.1)
    · simpa only [E, HalfOpenLatticeBox.axisSlab, Function.update_of_ne hj, le_refl, true_and, and_true] using
        (hBA j).2.1
  have hL : lo = B.lower axis ∨ (C : ℤ) ≤ B.lower axis - lo := by
    unfold lo
    split
    · exact hLeft.imp Eq.symm id
    · exact Or.inl rfl
  have hR : hi = B.upper axis ∨ (C : ℤ) ≤ hi - B.upper axis := by
    unfold hi
    split
    · exact hRight.imp Eq.symm id
    · exact Or.inl rfl
  have hTile := fill B axis lo hi hLower.2 (hBA axis).2.1 hUpper.1 hL hR hWide hPeriods
  refine ⟨E, hEA, hBE, fun j hj => by simp only [E, HalfOpenLatticeBox.axisSlab, Function.update_of_ne hj,
    and_self], ?_, ?_, ?_, hTile⟩
  · simp only [E, HalfOpenLatticeBox.axisSlab, Function.update_self, lo]
    split
    · exact Or.inl rfl
    · exact Or.inr (le_of_not_gt ‹_›)
  · simp only [E, HalfOpenLatticeBox.axisSlab, Function.update_self, hi]
    split
    · exact Or.inl rfl
    · exact Or.inr (le_of_not_gt ‹_›)
  · simp only [E, HalfOpenLatticeBox.axisSlab, Function.update_self]
    constructor
    · unfold lo
      split
      · assumption
      · simpa only [sub_self] using hPos
    · unfold hi
      split
      · assumption
      · simpa only [sub_self] using hPos

end ContinuousRectangleTilings
