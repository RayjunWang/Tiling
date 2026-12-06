import Theorems.RectangleTilingsForeignPaddedAxes

/-! Make an actual foreign carrier wide on every projected axis,
preserving its movie interval and the chosen target normal phase. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace ContinuousRectangleTilings

theorem TwoAxisCondition.exists_wide_foreignCarrier_four_with_helper_period
    {P : Finset (Box 4)} (hP : TwoAxisCondition P) (M : ℕ+)
    (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)) :
    ∃ C : ℕ, ∀ (A B : HalfOpenLatticeBox 4) (movie own target helper : Fin 4) (floor : ℕ),
      movie ≠ own → helper ≠ movie → helper ≠ own → helper ≠ target →
      B.IsNestedIn A → (∀ j, (C : ℤ) ≤ B.upper j - B.lower j) →
      (M : ℤ) ∣ B.upper movie - B.lower movie → (M : ℤ) ∣ B.upper own - B.lower own →
      (∀ j ≠ movie, (j = helper ∨ B.upper j - B.lower j < (floor : ℤ)) →
        ((C + floor + (M : ℕ) : ℕ) : ℤ) ≤ A.upper j - B.upper j ∨
          ((C + floor + (M : ℕ) : ℕ) : ℤ) ≤ B.lower j - A.lower j) →
      ∃ E : HalfOpenLatticeBox 4, E.IsNestedIn A ∧ B.IsNestedIn E ∧
        (∀ j ≠ movie, (floor : ℤ) ≤ E.upper j - E.lower j) ∧
        E.lower movie = B.lower movie ∧ E.upper movie = B.upper movie ∧
        (M : ℤ) ∣ B.lower target - E.lower target ∧ (M : ℤ) ∣ E.upper target - B.upper target ∧
        (∀ j, B.lower j - E.lower j < ((C + floor + (M : ℕ) : ℕ) : ℤ) ∧
          E.upper j - B.upper j < ((C + floor + (M : ℕ) : ℕ) : ℤ)) ∧
        ((M : ℤ) ∣ E.upper helper - E.lower helper) ∧
        FiniteRegionTiling P (E.finsetCells \ B.finsetCells) := by
  obtain ⟨C₀, first⟩ := hP.exists_periodicCarrier_either_padding_floor_four M hM
  obtain ⟨C₁, rest⟩ := hP.exists_foreign_paddedAxes_four M hM
  let C := max C₀ C₁
  refine ⟨C, ?_⟩
  intro A B movie own target helper floor hmo hhm hho hht hB hWide hMovie hOwn hRoom
  have h₀ : (C₀ : ℤ) ≤ C := Int.ofNat_le.mpr (le_max_left _ _)
  have h₁ : (C₁ : ℤ) ≤ C := Int.ofNat_le.mpr (le_max_right _ _)
  have budget (R : ℕ) (hR : (R : ℤ) ≤ C) :
      (((R + floor + (M : ℕ) : ℕ) : ℤ)) ≤ (((C + floor + (M : ℕ) : ℕ) : ℤ)) := by
    push_cast
    omega
  have hPeriod : ∃ p q : Fin 4, p ≠ q ∧ p ≠ helper ∧ q ≠ helper ∧
      (M : ℤ) ∣ B.upper p - B.lower p ∧ (M : ℤ) ∣ B.upper q - B.lower q :=
    ⟨movie, own, hmo, hhm.symm, hho.symm, hMovie, hOwn⟩
  obtain ⟨F, hFA, hBF, hHelper, hGain, hSame, hCap₀, hTile₀⟩ :=
    first A B helper floor hB (fun j _ => h₀.trans (hWide j)) hPeriod
      ((hRoom helper hhm (Or.inl rfl)).imp ((budget C₀ h₀).trans) ((budget C₀ h₀).trans))
  let J := Finset.univ.filter fun j : Fin 4 => j ≠ movie ∧ j ≠ helper
  have hJ (j : Fin 4) : j ∈ J ↔ j ≠ movie ∧ j ≠ helper := by simp [J]
  have hFWidth (j : Fin 4) : (C₁ : ℤ) ≤ F.upper j - F.lower j := by
    have h := (h₁.trans (hWide j))
    have hSide := hBF j
    omega
  have hFM : (M : ℤ) ∣ F.upper movie - F.lower movie := by
    obtain ⟨hl, hh⟩ := hSame movie hhm.symm
    rwa [hl, hh]
  have hFRoom (j : Fin 4) (hj : j ∈ J) (hf : F.upper j - F.lower j < (floor : ℤ)) :
      ((C₁ + floor + (M : ℕ) : ℕ) : ℤ) ≤ A.upper j - F.upper j ∨
        ((C₁ + floor + (M : ℕ) : ℕ) : ℤ) ≤ F.lower j - A.lower j := by
    obtain ⟨hjm, hjh⟩ := (hJ j).mp hj
    obtain ⟨hl, hh⟩ := hSame j hjh
    rw [hl, hh] at hf ⊢
    exact (hRoom j hjm (Or.inr hf)).imp ((budget C₁ h₁).trans) ((budget C₁ h₁).trans)
  have hmJ : movie ∉ J := fun h => ((hJ movie).mp h).1 rfl
  have hhJ : helper ∉ J := fun h => ((hJ helper).mp h).2 rfl
  obtain ⟨E, hEA, hFE, hWideE, hStay, hCap₁, hPhase, hTile₁⟩ :=
    rest A F movie helper J floor hFA hFWidth hhm.symm hmJ hhJ hFM hHelper hFRoom
  have hBE : B.IsNestedIn E := fun j =>
    ⟨(hFE j).1.trans (hBF j).1, (hBF j).2.1, (hBF j).2.2.trans (hFE j).2.2⟩
  have hTogether := FiniteRegionTiling.tile_nested_shells hBF.finsetCells_subset hFE.finsetCells_subset hTile₀ hTile₁
  have hEM := hStay movie hmJ
  have hFM₀ := hSame movie hhm.symm
  have hStagePhase := hPhase target
  have hFtarget := hSame target hht.symm
  rw [hFtarget.1, hFtarget.2] at hStagePhase
  refine ⟨E, hEA, hBE, ?_, hEM.1.trans hFM₀.1, hEM.2.trans hFM₀.2, hStagePhase.1, hStagePhase.2, ?_, ?_, hTogether⟩
  · intro j hj
    by_cases he : j = helper
    · subst j
      obtain ⟨hl, hh⟩ := hStay helper hhJ
      rw [hl, hh]
      have ho := (hB helper).2.1
      omega
    · exact hWideE j ((hJ j).mpr ⟨hj, he⟩)
  · intro j
    by_cases hj : j = helper
    · subst j
      obtain ⟨hl, hh⟩ := hStay helper hhJ
      rw [hl, hh]
      exact ⟨(hCap₀ helper).1.trans_le (budget C₀ h₀), (hCap₀ helper).2.trans_le (budget C₀ h₀)⟩
    · obtain ⟨hl, hh⟩ := hSame j hj
      rw [← hl, ← hh]
      exact ⟨(hCap₁ j).1.trans_le (budget C₁ h₁), (hCap₁ j).2.trans_le (budget C₁ h₁)⟩

  · obtain ⟨hlo, hhi⟩ := hStay helper hhJ
    rwa [hlo, hhi]

theorem TwoAxisCondition.exists_wide_foreignCarrier_four
    {P : Finset (Box 4)} (hP : TwoAxisCondition P) (M : ℕ+)
    (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)) :
    ∃ C : ℕ, ∀ (A B : HalfOpenLatticeBox 4) (movie own target helper : Fin 4) (floor : ℕ),
      movie ≠ own → helper ≠ movie → helper ≠ own → helper ≠ target →
      B.IsNestedIn A → (∀ j, (C : ℤ) ≤ B.upper j - B.lower j) →
      (M : ℤ) ∣ B.upper movie - B.lower movie → (M : ℤ) ∣ B.upper own - B.lower own →
      (∀ j ≠ movie, (j = helper ∨ B.upper j - B.lower j < (floor : ℤ)) →
        ((C + floor + (M : ℕ) : ℕ) : ℤ) ≤ A.upper j - B.upper j ∨
          ((C + floor + (M : ℕ) : ℕ) : ℤ) ≤ B.lower j - A.lower j) →
      ∃ E : HalfOpenLatticeBox 4, E.IsNestedIn A ∧ B.IsNestedIn E ∧
        (∀ j ≠ movie, (floor : ℤ) ≤ E.upper j - E.lower j) ∧
        E.lower movie = B.lower movie ∧ E.upper movie = B.upper movie ∧
        (M : ℤ) ∣ B.lower target - E.lower target ∧ (M : ℤ) ∣ E.upper target - B.upper target ∧
        (∀ j, B.lower j - E.lower j < ((C + floor + (M : ℕ) : ℕ) : ℤ) ∧
          E.upper j - B.upper j < ((C + floor + (M : ℕ) : ℕ) : ℤ)) ∧
        FiniteRegionTiling P (E.finsetCells \ B.finsetCells) := by
  obtain ⟨C, pad⟩ := hP.exists_wide_foreignCarrier_four_with_helper_period M hM
  refine ⟨C, ?_⟩
  intro A B movie own target helper floor hmo hhm hho hht hB hWide hMovie hOwn hRoom
  obtain ⟨E, hEA, hBE, hWideE, hL, hU, hPL, hPU, hGrow, _, hTile⟩ :=
    pad A B movie own target helper floor hmo hhm hho hht hB hWide hMovie hOwn hRoom
  exact ⟨E, hEA, hBE, hWideE, hL, hU, hPL, hPU, hGrow, hTile⟩

end ContinuousRectangleTilings
