import Theorems.RectangleTilingsPositiveCarrierAlignment
import Theorems.RectangleTilingsPhaseTransportWindow

/-! Align a reserve on a central period window while keeping its cap portions. -/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

/-- Align a carrier where it meets the central phase window. Existing
parts that enter an outer cap keep their literal normal endpoints.
Only the central interval needs aligned endpoints after clipping. -/
theorem TwoAxisCondition.exists_uniform_positive_phaseCarrier_acrossCaps_four {P : Finset (Box 4)}
    (hP : TwoAxisCondition P) :
    ∃ C : ℕ, ∀ (M : ℕ+) (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)),
    ∀ (A B : HalfOpenLatticeBox 4) (i : Fin 4) (start finish phase : ℤ),
      A.lower i ≤ start → finish ≤ A.upper i → start ≤ finish →
      start ≡ phase [ZMOD (M : ℤ)] → finish ≡ phase [ZMOD (M : ℤ)] →
      B.IsNestedIn A →
      B.lower i < finish → start < B.upper i →
      (B.lower i ≤ start ∨ (C : ℤ) + (M : ℤ) ≤ B.lower i - start) →
      (finish ≤ B.upper i ∨ (C : ℤ) + (M : ℤ) ≤ finish - B.upper i) →
      (∀ j ≠ i, (C : ℤ) ≤ B.upper j - B.lower j) →
      (∃ p q : Fin 4, p ≠ q ∧ p ≠ i ∧ q ≠ i ∧
        (M : ℤ) ∣ B.upper p - B.lower p ∧ (M : ℤ) ∣ B.upper q - B.lower q) →
      ∃ lo hi : ℤ,
        let E := B.axisSlab i lo hi
        E.IsNestedIn A ∧ B.IsNestedIn E ∧
        max start lo ≡ phase [ZMOD (M : ℤ)] ∧ min finish hi ≡ phase [ZMOD (M : ℤ)] ∧
        (lo < start → lo = B.lower i) ∧ (finish < hi → hi = B.upper i) ∧
        B.lower i - lo < (C : ℤ) + (M : ℤ) ∧ hi - B.upper i < (C : ℤ) + (M : ℤ) ∧
        FiniteRegionTiling P (E.finsetCells \ B.finsetCells) := by
  obtain ⟨C, fill⟩ := exists_uniform_twoPeriodicBoxTiling_threshold_four hP
  refine ⟨C, ?_⟩
  intro M hM A B i start finish phase hStart hFinish hOrdered hs hf hB hMeetL hMeetR hSepL hSepR hWidth hPeriods
  obtain ⟨a, b, ha, hb, ha₁, ha₂, hb₁, hb₂⟩ :=
    exists_phasePadding_endpoints M M.pos phase (B.lower i) (B.upper i) C
  have hMpos : (0 : ℤ) < (M : ℤ) := by exact_mod_cast M.pos
  obtain ⟨lo, hLoA, hLoB, hLoC, hLPhase, hLRead, hLSize⟩ : ∃ lo : ℤ,
      A.lower i ≤ lo ∧ lo ≤ B.lower i ∧ (lo = B.lower i ∨ (C : ℤ) ≤ B.lower i - lo) ∧
      max start lo ≡ phase [ZMOD (M : ℤ)] ∧ (lo < start → lo = B.lower i) ∧
      B.lower i - lo < (C : ℤ) + (M : ℤ) := by
    rcases hSepL with h | h
    · refine ⟨B.lower i, (hB i).1, le_rfl, Or.inl rfl, ?_, fun _ => rfl, by omega⟩
      simpa only [max_eq_left h] using hs
    · have hsa : start ≤ a := by omega
      refine ⟨a, hStart.trans hsa, by omega, Or.inr (by omega), ?_, fun h => (h.not_ge hsa).elim, by omega⟩
      simpa only [max_eq_right hsa] using ha
  obtain ⟨hi, hHiA, hHiB, hHiC, hUPhase, hURead, hUSize⟩ : ∃ hi : ℤ,
      hi ≤ A.upper i ∧ B.upper i ≤ hi ∧ (hi = B.upper i ∨ (C : ℤ) ≤ hi - B.upper i) ∧
      min finish hi ≡ phase [ZMOD (M : ℤ)] ∧ (finish < hi → hi = B.upper i) ∧
      hi - B.upper i < (C : ℤ) + (M : ℤ) := by
    rcases hSepR with h | h
    · refine ⟨B.upper i, (hB i).2.2, le_rfl, Or.inl rfl, ?_, fun _ => rfl, by omega⟩
      simpa only [min_eq_left h] using hf
    · have hbf : b ≤ finish := by omega
      refine ⟨b, hbf.trans hFinish, by omega, Or.inr (by omega), ?_, fun h => (h.not_ge hbf).elim, by omega⟩
      simpa only [min_eq_right hbf] using hb
  refine ⟨lo, hi, ?_, ?_, hLPhase, hUPhase, hLRead, hURead, hLSize, hUSize, ?_⟩
  · intro j
    by_cases hj : j = i
    · subst j
      simpa [HalfOpenLatticeBox.axisSlab] using
        And.intro hLoA (And.intro (hLoB.trans ((hB i).2.1.trans hHiB)) hHiA)
    · simpa [HalfOpenLatticeBox.axisSlab, Function.update_of_ne hj] using hB j
  · intro j
    by_cases hj : j = i
    · subst j
      simpa [HalfOpenLatticeBox.axisSlab] using And.intro hLoB (And.intro (hB i).2.1 hHiB)
    · simp [HalfOpenLatticeBox.axisSlab, Function.update_of_ne hj, (hB j).2.1]
  · exact axisSlab_positive_padding_four M C (fill M hM) B i lo hi (hB i).2.1 hLoB hHiB hLoC hHiC hWidth hPeriods

theorem TwoAxisCondition.exists_positive_phaseCarrier_acrossCaps_four {P : Finset (Box 4)}
    (hP : TwoAxisCondition P) (M : ℕ+) (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)) :
    ∃ C : ℕ, ∀ (A B : HalfOpenLatticeBox 4) (i : Fin 4) (start finish phase : ℤ),
      A.lower i ≤ start → finish ≤ A.upper i → start ≤ finish →
      start ≡ phase [ZMOD (M : ℤ)] → finish ≡ phase [ZMOD (M : ℤ)] →
      B.IsNestedIn A →
      B.lower i < finish → start < B.upper i →
      (B.lower i ≤ start ∨ (C : ℤ) + (M : ℤ) ≤ B.lower i - start) →
      (finish ≤ B.upper i ∨ (C : ℤ) + (M : ℤ) ≤ finish - B.upper i) →
      (∀ j ≠ i, (C : ℤ) ≤ B.upper j - B.lower j) →
      (∃ p q : Fin 4, p ≠ q ∧ p ≠ i ∧ q ≠ i ∧
        (M : ℤ) ∣ B.upper p - B.lower p ∧ (M : ℤ) ∣ B.upper q - B.lower q) →
      ∃ lo hi : ℤ,
        let E := B.axisSlab i lo hi
        E.IsNestedIn A ∧ B.IsNestedIn E ∧
        max start lo ≡ phase [ZMOD (M : ℤ)] ∧ min finish hi ≡ phase [ZMOD (M : ℤ)] ∧
        (lo < start → lo = B.lower i) ∧ (finish < hi → hi = B.upper i) ∧
        B.lower i - lo < (C : ℤ) + (M : ℤ) ∧ hi - B.upper i < (C : ℤ) + (M : ℤ) ∧
        FiniteRegionTiling P (E.finsetCells \ B.finsetCells) := by
  obtain ⟨C, solve⟩ := hP.exists_uniform_positive_phaseCarrier_acrossCaps_four
  exact ⟨C, solve M hM⟩

end ContinuousRectangleTilings

