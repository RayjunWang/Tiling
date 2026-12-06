import Theorems.RectangleTilingsPositiveCarrierAlignment

/-! Align the reserve of a foreign stream with a processor that uses another phase. -/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

/-- First enlarge a short side of a straight carrier to a period
multiple. The added side prism has the two unchanged periodic axes. -/
theorem TwoAxisCondition.exists_periodicCarrier_side_padding_four {P : Finset (Box 4)}
    (hP : TwoAxisCondition P) (M : ℕ+) (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)) :
    ∃ C : ℕ, ∀ (ambient B : HalfOpenLatticeBox 4) (axis : Fin 4),
      B.IsNestedIn ambient →
      (∀ j ≠ axis, (C : ℤ) ≤ B.upper j - B.lower j) →
      (∃ p q : Fin 4, p ≠ q ∧ p ≠ axis ∧ q ≠ axis ∧
        (M : ℤ) ∣ B.upper p - B.lower p ∧ (M : ℤ) ∣ B.upper q - B.lower q) →
      ((C + (M : ℕ) : ℕ) : ℤ) ≤ ambient.upper axis - B.upper axis →
      ∃ hi : ℤ,
        let E := B.axisSlab axis (B.lower axis) hi
        E.IsNestedIn ambient ∧ B.IsNestedIn E ∧
        (M : ℤ) ∣ hi - B.lower axis ∧ hi - B.upper axis < ((C + (M : ℕ) : ℕ) : ℤ) ∧
        FiniteRegionTiling P (E.finsetCells \ B.finsetCells) := by
  obtain ⟨C, fill⟩ := exists_twoPeriodicBoxTiling_threshold_four hP M hM
  refine ⟨C, ?_⟩
  intro A B i hB hWidth hPeriod hGap
  let width := B.upper i - B.lower i
  let length := roundUpMultiple (M : ℕ) (width + (C : ℤ))
  let hi := B.lower i + length
  let E := B.axisSlab i (B.lower i) hi
  let T := B.axisSlab i (B.upper i) hi
  obtain ⟨hDiv, hLen, hLenUpper⟩ := roundUpMultiple_spec M.pos (width + (C : ℤ))
  change (M : ℤ) ∣ length at hDiv
  change width + (C : ℤ) ≤ length at hLen
  change length < width + (C : ℤ) + (M : ℤ) at hLenUpper
  have hLower : (C : ℤ) ≤ hi - B.upper i := by dsimp [hi, width] at *; omega
  have hUpper : hi - B.upper i < ((C + (M : ℕ) : ℕ) : ℤ) := by
    push_cast
    dsimp [hi, width] at *
    omega
  have hIn : B.upper i ≤ hi := by omega
  have hOut : hi ≤ A.upper i := by omega
  have hE : E.IsNestedIn A := by
    intro j
    by_cases hj : j = i
    · subst j
      simpa [E, HalfOpenLatticeBox.axisSlab] using
        And.intro (hB i).1 (And.intro ((hB i).2.1.trans hIn) hOut)
    · simpa [E, HalfOpenLatticeBox.axisSlab, Function.update_of_ne hj] using hB j
  have hBE : B.IsNestedIn E := by
    intro j
    by_cases hj : j = i
    · subst j
      simpa [E, HalfOpenLatticeBox.axisSlab] using And.intro (hB i).2.1 hIn
    · simp [E, HalfOpenLatticeBox.axisSlab, Function.update_of_ne hj, (hB j).2.1]
  have hCover : E.finsetCells \ B.finsetCells = T.finsetCells := by
    ext x
    have hB' : x ∈ B.finsetCells ↔ B.lower i ≤ x i ∧ x i < B.upper i ∧
        ∀ j ≠ i, B.lower j ≤ x j ∧ x j < B.upper j := by
      simpa only [HalfOpenLatticeBox.axisSlab_eq_self] using
        B.mem_axisSlab_finsetCells i (B.lower i) (B.upper i) x
    simp only [E, T, Finset.mem_sdiff, HalfOpenLatticeBox.mem_axisSlab_finsetCells, hB']
    constructor
    · rintro ⟨⟨ha, hb, ht⟩, hn⟩
      exact ⟨le_of_not_gt (fun h => hn ⟨ha, h, ht⟩), hb, ht⟩
    · rintro ⟨ha, hb, ht⟩
      exact ⟨⟨(hB i).2.1.trans ha, hb, ht⟩, fun h => h.2.1.not_ge ha⟩
  have hT : FiniteRegionTiling P T.finsetCells := by
    apply fill
    · intro j
      by_cases hj : j = i
      · subst j
        simpa [T, HalfOpenLatticeBox.axisSlab] using hLower
      · simpa [T, HalfOpenLatticeBox.axisSlab, Function.update_of_ne hj] using hWidth j hj
    obtain ⟨p, q, hpq, hp, hq, hD₁, hD₂⟩ := hPeriod
    exact ⟨p, q, hpq,
      by simpa [T, HalfOpenLatticeBox.axisSlab, Function.update_of_ne hp] using hD₁,
      by simpa [T, HalfOpenLatticeBox.axisSlab, Function.update_of_ne hq] using hD₂⟩
  refine ⟨hi, hE, hBE, ?_, hUpper, hCover.symm ▸ hT⟩
  simpa only [hi, add_sub_cancel_left] using hDiv

/-- Any foreign straight carrier with literal normal and movie periods
admits a positively padded reserve for the target phase. This applies
also to a different phase of the same normal direction. -/
theorem TwoAxisCondition.exists_phaseAlignedStraightCarrier_four {P : Finset (Box 4)}
    (hP : TwoAxisCondition P) (M : ℕ+) (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)) :
    ∃ C : ℕ, 0 < C ∧ ∀ (A B : HalfOpenLatticeBox 4) (movie own target j : Fin 4) (phase : ℤ),
      own ≠ movie → target ≠ movie → j ≠ movie → j ≠ own → j ≠ target →
      B.IsNestedIn A → (∀ k, (C : ℤ) ≤ B.upper k - B.lower k) →
      (M : ℤ) ∣ B.upper own - B.lower own → (M : ℤ) ∣ B.upper movie - B.lower movie →
      ((C + (M : ℕ) : ℕ) : ℤ) ≤ A.upper j - B.upper j →
      A.lower target ≡ phase [ZMOD (M : ℤ)] → A.upper target ≡ phase [ZMOD (M : ℤ)] →
      (B.lower target = A.lower target ∨ ((C + (M : ℕ) : ℕ) : ℤ) ≤ B.lower target - A.lower target) →
      (B.upper target = A.upper target ∨ ((C + (M : ℕ) : ℕ) : ℤ) ≤ A.upper target - B.upper target) →
      ∃ E : HalfOpenLatticeBox 4, E.IsNestedIn A ∧ B.IsNestedIn E ∧
        E.lower target ≡ phase [ZMOD (M : ℤ)] ∧ E.upper target ≡ phase [ZMOD (M : ℤ)] ∧
        (M : ℤ) ∣ E.upper movie - E.lower movie ∧
        ((∀ k ≠ target, k ≠ j → E.lower k = B.lower k ∧ E.upper k = B.upper k)) ∧
        (∀ k, B.lower k - E.lower k < ((C + (M : ℕ) : ℕ) : ℤ) ∧
          E.upper k - B.upper k < ((C + (M : ℕ) : ℕ) : ℤ)) ∧
        FiniteRegionTiling P (E.finsetCells \ B.finsetCells) := by
  obtain ⟨c, side⟩ := hP.exists_periodicCarrier_side_padding_four M hM
  obtain ⟨d, align⟩ := hP.exists_phaseAlignedCarrier_padding_four M hM
  let C := max 1 (max c d)
  refine ⟨C, (Nat.zero_lt_one).trans_le (le_max_left _ _), ?_⟩
  intro A B w i t j phase hi ht hjw hji hjt hB hWidth hI hW hRoom hAL hAU hBL hBU
  have hc : c ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have hd : d ≤ C := (le_max_right _ _).trans (le_max_right _ _)
  have hcJ : ((c + (M : ℕ) : ℕ) : ℤ) ≤ ((C + (M : ℕ) : ℕ) : ℤ) := by
    exact_mod_cast Nat.add_le_add_right hc (M : ℕ)
  have hdJ : ((d + (M : ℕ) : ℕ) : ℤ) ≤ ((C + (M : ℕ) : ℕ) : ℤ) := by
    exact_mod_cast Nat.add_le_add_right hd (M : ℕ)
  have hPositive : (0 : ℤ) < ((C + (M : ℕ) : ℕ) : ℤ) := by
    exact_mod_cast Nat.add_pos_right C M.pos
  obtain ⟨u, hUA, hBU', hJ, hUpper, hSide⟩ := side A B j hB
    (fun k _ => (Int.ofNat_le.mpr hc).trans (hWidth k)) ⟨i, w, hi, Ne.symm hji, Ne.symm hjw, hI, hW⟩
    (hcJ.trans hRoom)
  let U := B.axisSlab j (B.lower j) u
  have hUlower (k : Fin 4) : U.lower k = B.lower k := by
    by_cases h : k = j
    · subst k; simp [U, HalfOpenLatticeBox.axisSlab]
    · simp [U, HalfOpenLatticeBox.axisSlab, Function.update_of_ne h]
  have hUupper (k : Fin 4) (h : k ≠ j) : U.upper k = B.upper k := by
    simp [U, HalfOpenLatticeBox.axisSlab, Function.update_of_ne h]
  have hDJ : (M : ℤ) ∣ U.upper j - U.lower j := by
    simpa [U, HalfOpenLatticeBox.axisSlab] using hJ
  have hDW : (M : ℤ) ∣ U.upper w - U.lower w := by
    rwa [hUupper w (Ne.symm hjw), hUlower w]
  have hWidthU (k : Fin 4) (_ : k ≠ t) : (d : ℤ) ≤ U.upper k - U.lower k := by
    have h := (hBU' k).2.2
    change B.upper k ≤ U.upper k at h
    rw [hUlower k]
    exact ((Int.ofNat_le.mpr hd).trans (hWidth k)).trans (sub_le_sub_right h _)
  have hL : U.lower t = A.lower t ∨ ((d + (M : ℕ) : ℕ) : ℤ) ≤ U.lower t - A.lower t := by
    rw [hUlower]
    exact hBL.imp id (hdJ.trans ·)
  have hR : U.upper t = A.upper t ∨ ((d + (M : ℕ) : ℕ) : ℤ) ≤ A.upper t - U.upper t := by
    rw [hUupper t (Ne.symm hjt)]
    exact hBU.imp id (hdJ.trans ·)
  obtain ⟨lo, hi, hEA, hUE, hl, hr, hLo, hHi, hAlign⟩ := align A U t phase hUA hWidthU
    ⟨j, w, hjw, hjt, Ne.symm ht, hDJ, hDW⟩ hAL hAU hL hR
  let E := U.axisSlab t lo hi
  have hOther (k : Fin 4) (hk : k ≠ t) : E.lower k = U.lower k ∧ E.upper k = U.upper k := by
    simp [E, HalfOpenLatticeBox.axisSlab, Function.update_of_ne hk]
  have hPeriods : (M : ℤ) ∣ E.upper w - E.lower w := by
    rwa [(hOther w (Ne.symm ht)).1, (hOther w (Ne.symm ht)).2]
  have hUnchanged (k : Fin 4) (hk : k ≠ t) (hkj : k ≠ j) :
      E.lower k = B.lower k ∧ E.upper k = B.upper k :=
    ⟨(hOther k hk).1.trans (hUlower k), (hOther k hk).2.trans (hUupper k hkj)⟩
  have hFinal : FiniteRegionTiling P (E.finsetCells \ B.finsetCells) :=
    FiniteRegionTiling.union_shells hBU'.finsetCells_subset hUE.finsetCells_subset hAlign hSide
  have hBE : B.IsNestedIn E := fun k =>
    ⟨(hUE k).1.trans (hBU' k).1, (hBU' k).2.1, (hBU' k).2.2.trans (hUE k).2.2⟩
  refine ⟨E, hEA, hBE, ?_, ?_, hPeriods, hUnchanged, ?_, hFinal⟩
  · simpa [E, HalfOpenLatticeBox.axisSlab] using hl
  · simpa [E, HalfOpenLatticeBox.axisSlab] using hr
  · intro k
    by_cases hkt : k = t
    · subst k
      rw [← hUlower t, ← hUupper t (Ne.symm hjt)]
      change U.lower t - Function.update U.lower t lo t < _ ∧
        Function.update U.upper t hi t - U.upper t < _
      rw [Function.update_self, Function.update_self]
      exact ⟨hLo.trans_le hdJ, hHi.trans_le hdJ⟩
    · rw [(hOther k hkt).1, (hOther k hkt).2, hUlower]
      refine ⟨by simpa using hPositive, ?_⟩
      by_cases hkj : k = j
      · subst k
        change Function.update B.upper j u j - B.upper j < _
        rw [Function.update_self]
        exact hUpper.trans_le hcJ
      · rw [hUupper k hkj]
        simpa using hPositive

end ContinuousRectangleTilings

