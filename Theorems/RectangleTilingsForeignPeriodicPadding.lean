import Theorems.RectangleTilingsStraightCarrierAlignment

/-! A foreign stream can acquire a late coarse width by a positive periodic collar.
The original stream is retained literally; only its upper endpoint moves.
-/

set_option autoImplicit false
set_option maxHeartbeats 2400000
noncomputable section

namespace ContinuousRectangleTilings

theorem TwoAxisCondition.exists_periodicCarrier_side_padding_floor_four
    {P : Finset (Box 4)} (hP : TwoAxisCondition P) (M : ℕ+)
    (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)) :
    ∃ C : ℕ, ∀ (ambient B : HalfOpenLatticeBox 4) (axis : Fin 4) (extra : ℕ),
      B.IsNestedIn ambient →
      (∀ j ≠ axis, (C : ℤ) ≤ B.upper j - B.lower j) →
      (∃ p q : Fin 4, p ≠ q ∧ p ≠ axis ∧ q ≠ axis ∧
        (M : ℤ) ∣ B.upper p - B.lower p ∧ (M : ℤ) ∣ B.upper q - B.lower q) →
      ((C + extra + (M : ℕ) : ℕ) : ℤ) ≤ ambient.upper axis - B.upper axis →
      ∃ hi : ℤ,
        let E := B.axisSlab axis (B.lower axis) hi
        E.IsNestedIn ambient ∧ B.IsNestedIn E ∧
        (M : ℤ) ∣ hi - B.lower axis ∧
        (extra : ℤ) ≤ hi - B.upper axis ∧
        hi - B.upper axis < ((C + extra + (M : ℕ) : ℕ) : ℤ) ∧
        FiniteRegionTiling P (E.finsetCells \ B.finsetCells) := by
  obtain ⟨C, fill⟩ := exists_twoPeriodicBoxTiling_threshold_four hP M hM
  refine ⟨C, ?_⟩
  intro A B i extra hB hWidth hPeriod hGap
  let width := B.upper i - B.lower i
  let length := roundUpMultiple (M : ℕ) (width + (C : ℤ) + extra)
  let hi := B.lower i + length
  let E := B.axisSlab i (B.lower i) hi
  let T := B.axisSlab i (B.upper i) hi
  obtain ⟨hDiv, hLen, hLenUpper⟩ := roundUpMultiple_spec M.pos (width + (C : ℤ) + extra)
  change (M : ℤ) ∣ length at hDiv
  change width + (C : ℤ) + extra ≤ length at hLen
  change length < width + (C : ℤ) + extra + (M : ℤ) at hLenUpper
  have hLower : (C : ℤ) ≤ hi - B.upper i := by dsimp [hi, width] at *; omega
  have hExtra : (extra : ℤ) ≤ hi - B.upper i := by dsimp [hi, width] at *; omega
  have hUpper : hi - B.upper i < ((C + extra + (M : ℕ) : ℕ) : ℤ) := by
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
  refine ⟨hi, hE, hBE, ?_, hExtra, hUpper, hCover.symm ▸ hT⟩
  simpa only [hi, add_sub_cancel_left] using hDiv

end ContinuousRectangleTilings
