import Theorems.RectangleTilingsProcessorAlignment
import Theorems.RectangleTilingsStationaryCollarExports

/-! Positive phase extension of literal foreign carriers. -/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

/-- Place aligned endpoints without moving the original box. Retain an
endpoint on the ambient face and make every other pad sufficiently wide. -/
theorem exists_phaseAlignedBox_in_ambient {d : ℕ} (ambient B : HalfOpenLatticeBox d)
    (hB : B.IsNestedIn ambient) (i : Fin d) (M gap : ℕ) (hM : 0 < M) (phase : ℤ)
    (hPhaseL : ambient.lower i ≡ phase [ZMOD (M : ℤ)])
    (hPhaseU : ambient.upper i ≡ phase [ZMOD (M : ℤ)])
    (hL : B.lower i = ambient.lower i ∨ (gap : ℤ) + (M : ℤ) ≤ B.lower i - ambient.lower i)
    (hU : B.upper i = ambient.upper i ∨ (gap : ℤ) + (M : ℤ) ≤ ambient.upper i - B.upper i) :
    ∃ lo hi : ℤ,
      let E := B.axisSlab i lo hi
      E.IsNestedIn ambient ∧ B.IsNestedIn E ∧
      lo ≡ phase [ZMOD (M : ℤ)] ∧ hi ≡ phase [ZMOD (M : ℤ)] ∧
      (lo = B.lower i ∨ (gap : ℤ) ≤ B.lower i - lo) ∧
      (hi = B.upper i ∨ (gap : ℤ) ≤ hi - B.upper i) ∧
      B.lower i - lo < (gap : ℤ) + (M : ℤ) ∧ hi - B.upper i < (gap : ℤ) + (M : ℤ) := by
  obtain ⟨a, b, ha, hb, ha₁, ha₂, hb₁, hb₂⟩ :=
    exists_phasePadding_endpoints M hM phase (B.lower i) (B.upper i) gap
  have hM' : (0 : ℤ) < (M : ℤ) := by exact_mod_cast hM
  obtain ⟨lo, hl₁, hl₂, hl₃, hl₄, hl₅⟩ : ∃ lo : ℤ,
      ambient.lower i ≤ lo ∧ lo ≤ B.lower i ∧ lo ≡ phase [ZMOD (M : ℤ)] ∧
      (lo = B.lower i ∨ (gap : ℤ) ≤ B.lower i - lo) ∧
      B.lower i - lo < (gap : ℤ) + (M : ℤ) := by
    rcases hL with h | h
    · exact ⟨B.lower i, h.ge, le_rfl, h.symm ▸ hPhaseL, Or.inl rfl, by omega⟩
    · exact ⟨a, by omega, by omega, ha, Or.inr (by omega), by omega⟩
  obtain ⟨hi, hu₁, hu₂, hu₃, hu₄, hu₅⟩ : ∃ hi : ℤ,
      B.upper i ≤ hi ∧ hi ≤ ambient.upper i ∧ hi ≡ phase [ZMOD (M : ℤ)] ∧
      (hi = B.upper i ∨ (gap : ℤ) ≤ hi - B.upper i) ∧
      hi - B.upper i < (gap : ℤ) + (M : ℤ) := by
    rcases hU with h | h
    · exact ⟨B.upper i, le_rfl, h.le, h.symm ▸ hPhaseU, Or.inl rfl, by omega⟩
    · exact ⟨b, by omega, by omega, hb, Or.inr (by omega), by omega⟩
  refine ⟨lo, hi, ?_, ?_, hl₃, hu₃, hl₄, hu₄, hl₅, hu₅⟩
  · intro j
    by_cases hj : j = i
    · subst j
      simpa [HalfOpenLatticeBox.axisSlab] using
        And.intro hl₁ (And.intro (hl₂.trans ((hB i).2.1.trans hu₁)) hu₂)
    · simpa [HalfOpenLatticeBox.axisSlab, Function.update_of_ne hj] using hB j
  · intro j
    by_cases hj : j = i
    · subst j
      simpa [HalfOpenLatticeBox.axisSlab] using And.intro hl₂ (And.intro (hB i).2.1 hu₁)
    · simp [HalfOpenLatticeBox.axisSlab, Function.update_of_ne hj, (hB j).2.1]

/-- Two unmodified periodic axes fill the left and right padding
around a literal normal interval. An endpoint may remain fixed. -/
theorem axisSlab_positive_padding_four {P : Finset (Box 4)} (M : ℕ+) (C : ℕ)
    (fill : ∀ (B : HalfOpenLatticeBox 4), (∀ j, (C : ℤ) ≤ B.upper j - B.lower j) →
      (∃ i j : Fin 4, i ≠ j ∧ (M : ℤ) ∣ B.upper i - B.lower i ∧ (M : ℤ) ∣ B.upper j - B.lower j) →
      FiniteRegionTiling P B.finsetCells)
    (B : HalfOpenLatticeBox 4) (i : Fin 4) (lo hi : ℤ)
    (hB : B.lower i ≤ B.upper i) (hLo : lo ≤ B.lower i) (hHi : B.upper i ≤ hi)
    (hL : lo = B.lower i ∨ (C : ℤ) ≤ B.lower i - lo)
    (hU : hi = B.upper i ∨ (C : ℤ) ≤ hi - B.upper i)
    (hWidth : ∀ j ≠ i, (C : ℤ) ≤ B.upper j - B.lower j)
    (hPeriod : ∃ p q : Fin 4, p ≠ q ∧ p ≠ i ∧ q ≠ i ∧
      (M : ℤ) ∣ B.upper p - B.lower p ∧ (M : ℤ) ∣ B.upper q - B.lower q) :
    FiniteRegionTiling P ((B.axisSlab i lo hi).finsetCells \ B.finsetCells) := by
  let left := B.axisSlab i lo (B.lower i)
  let right := B.axisSlab i (B.upper i) hi
  have hFill (a b : ℤ) (h : a = b ∨ (C : ℤ) ≤ b - a) :
      FiniteRegionTiling P (B.axisSlab i a b).finsetCells := by
    rcases h with rfl | h
    · have he : (B.axisSlab i a a).finsetCells = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro x hx
        have hx' := (B.mem_axisSlab_finsetCells i a a x).mp hx
        exact hx'.2.1.not_ge hx'.1
      rw [he]
      exact FiniteRegionTiling.empty P
    · apply fill
      · intro j
        by_cases hj : j = i
        · subst j
          simpa [HalfOpenLatticeBox.axisSlab] using h
        · simpa [HalfOpenLatticeBox.axisSlab, Function.update_of_ne hj] using hWidth j hj
      obtain ⟨p, q, hpq, hpi, hqi, hp, hq⟩ := hPeriod
      exact ⟨p, q, hpq,
        by simpa [HalfOpenLatticeBox.axisSlab, Function.update_of_ne hpi] using hp,
        by simpa [HalfOpenLatticeBox.axisSlab, Function.update_of_ne hqi] using hq⟩
  have hDisj : Disjoint left.finsetCells right.finsetCells := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    have hx' := (B.mem_axisSlab_finsetCells i lo (B.lower i) x).mp hx
    have hy' := (B.mem_axisSlab_finsetCells i (B.upper i) hi x).mp hy
    exact hx'.2.1.not_ge (hB.trans hy'.1)
  have hCover : left.finsetCells ∪ right.finsetCells = (B.axisSlab i lo hi).finsetCells \ B.finsetCells := by
    ext x
    simp only [left, right, Finset.mem_union, Finset.mem_sdiff, HalfOpenLatticeBox.mem_axisSlab_finsetCells]
    have hMiddle : x ∈ B.finsetCells ↔ B.lower i ≤ x i ∧ x i < B.upper i ∧
        ∀ j ≠ i, B.lower j ≤ x j ∧ x j < B.upper j := by
      simpa only [HalfOpenLatticeBox.axisSlab_eq_self] using
        B.mem_axisSlab_finsetCells i (B.lower i) (B.upper i) x
    rw [hMiddle]
    constructor
    · rintro (⟨h₁, h₂, h₃⟩ | ⟨h₁, h₂, h₃⟩)
      · exact ⟨⟨h₁, h₂.trans_le (hB.trans hHi), h₃⟩, fun hh => h₂.not_ge hh.1⟩
      · exact ⟨⟨(hLo.trans hB).trans h₁, h₂, h₃⟩, fun hh => hh.2.1.not_ge h₁⟩
    · rintro ⟨⟨h₁, h₂, h₃⟩, hh⟩
      by_cases hx : x i < B.lower i
      · exact Or.inl ⟨h₁, hx, h₃⟩
      · exact Or.inr ⟨le_of_not_gt (fun h => hh ⟨le_of_not_gt hx, h, h₃⟩), h₂, h₃⟩
  rw [← hCover]
  exact (hFill lo (B.lower i) hL).union (hFill (B.upper i) hi (hU.imp Eq.symm id)) hDisj

/-- The difference between an aligned carrier and the original
carrier is positively tiled by two transverse-periodic caps. -/
theorem TwoAxisCondition.exists_phaseAlignedCarrier_padding_four {P : Finset (Box 4)}
    (hP : TwoAxisCondition P) (M : ℕ+) (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)) :
    ∃ C : ℕ, ∀ (ambient B : HalfOpenLatticeBox 4) (i : Fin 4) (phase : ℤ),
    B.IsNestedIn ambient → (∀ j ≠ i, (C : ℤ) ≤ B.upper j - B.lower j) →
    (∃ p q : Fin 4, p ≠ q ∧ p ≠ i ∧ q ≠ i ∧
      ((M : ℕ) : ℤ) ∣ B.upper p - B.lower p ∧ ((M : ℕ) : ℤ) ∣ B.upper q - B.lower q) →
    ambient.lower i ≡ phase [ZMOD ((M : ℕ) : ℤ)] →
    ambient.upper i ≡ phase [ZMOD ((M : ℕ) : ℤ)] →
    (B.lower i = ambient.lower i ∨ ((C + (M : ℕ) : ℕ) : ℤ) ≤ B.lower i - ambient.lower i) →
    (B.upper i = ambient.upper i ∨ ((C + (M : ℕ) : ℕ) : ℤ) ≤ ambient.upper i - B.upper i) →
    ∃ lo hi : ℤ,
      let E := B.axisSlab i lo hi
      E.IsNestedIn ambient ∧ B.IsNestedIn E ∧
      lo ≡ phase [ZMOD ((M : ℕ) : ℤ)] ∧ hi ≡ phase [ZMOD ((M : ℕ) : ℤ)] ∧
      B.lower i - lo < ((C + (M : ℕ) : ℕ) : ℤ) ∧ hi - B.upper i < ((C + (M : ℕ) : ℕ) : ℤ) ∧
      FiniteRegionTiling P (E.finsetCells \ B.finsetCells) := by
  obtain ⟨C, fill⟩ := exists_twoPeriodicBoxTiling_threshold_four hP M hM
  refine ⟨C, ?_⟩
  intro A B i phase hB hWidth hPeriod hPL hPU hBL hBU
  obtain ⟨lo, hi, hA, hIn, hl, hu, hL, hU, hBoundL, hBoundU⟩ :=
    exists_phaseAlignedBox_in_ambient A B hB i M C M.pos phase hPL hPU
      (by simpa only [Nat.cast_add] using hBL) (by simpa only [Nat.cast_add] using hBU)
  have hLo : lo ≤ B.lower i := by
    simpa [HalfOpenLatticeBox.axisSlab] using (hIn i).1
  have hHi : B.upper i ≤ hi := by
    simpa [HalfOpenLatticeBox.axisSlab] using (hIn i).2.2
  refine ⟨lo, hi, hA, hIn, hl, hu, ?_, ?_, ?_⟩
  · simpa only [Nat.cast_add] using hBoundL
  · simpa only [Nat.cast_add] using hBoundU
  · exact axisSlab_positive_padding_four M C fill B i lo hi (hB i).2.1 hLo hHi hL hU hWidth hPeriod

end ContinuousRectangleTilings
