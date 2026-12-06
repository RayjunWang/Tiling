import Theorems.RectangleTilingsStationaryCollarExports

/-! Add any specified periodic thickness from either side while retaining
the original endpoint phase and the other three coordinates. -/

set_option autoImplicit false
set_option maxHeartbeats 900000

namespace ContinuousRectangleTilings

theorem TwoAxisCondition.exists_exact_side_padding_four
    {P : Finset (Box 4)} (hP : TwoAxisCondition P) (M : ℕ+)
    (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)) :
    ∃ C : ℕ, ∀ (A B : HalfOpenLatticeBox 4) (axis : Fin 4) (amount : ℤ),
      B.IsNestedIn A → (∀ j ≠ axis, (C : ℤ) ≤ B.upper j - B.lower j) →
      (∃ p q : Fin 4, p ≠ q ∧ p ≠ axis ∧ q ≠ axis ∧
        (M : ℤ) ∣ B.upper p - B.lower p ∧ (M : ℤ) ∣ B.upper q - B.lower q) →
      (C : ℤ) ≤ amount →
      (amount ≤ A.upper axis - B.upper axis ∨ amount ≤ B.lower axis - A.lower axis) →
      ∃ E : HalfOpenLatticeBox 4, E.IsNestedIn A ∧ B.IsNestedIn E ∧
        ((B.lower axis - E.lower axis = 0 ∧ E.upper axis - B.upper axis = amount) ∨
          (B.lower axis - E.lower axis = amount ∧ E.upper axis - B.upper axis = 0)) ∧
        (∀ j ≠ axis, E.lower j = B.lower j ∧ E.upper j = B.upper j) ∧
        FiniteRegionTiling P (E.finsetCells \ B.finsetCells) := by
  obtain ⟨C, fill⟩ := exists_twoPeriodicBoxTiling_threshold_four hP M hM
  refine ⟨C, ?_⟩
  intro A B axis amount hB hW hPeriod hAmount hGap
  have hNonneg : 0 ≤ amount := (Int.natCast_nonneg _).trans hAmount
  have hFill (lo hi : ℤ) (h : hi - lo = amount) :
      FiniteRegionTiling P (B.axisSlab axis lo hi).finsetCells := by
    apply fill
    · intro j
      by_cases hj : j = axis
      · subst j
        simpa only [HalfOpenLatticeBox.axisSlab, Function.update_self, h] using hAmount
      · simpa only [HalfOpenLatticeBox.axisSlab, Function.update_of_ne hj] using hW j hj
    obtain ⟨p, q, hpq, hp, hq, hpd, hqd⟩ := hPeriod
    refine ⟨p, q, hpq, ?_, ?_⟩
    · simpa only [HalfOpenLatticeBox.axisSlab, Function.update_of_ne hp] using hpd
    · simpa only [HalfOpenLatticeBox.axisSlab, Function.update_of_ne hq] using hqd
  have hBase := (hB axis).2.1
  have hPair (lo hi : ℤ) (hLo : A.lower axis ≤ lo) (hl : lo ≤ B.lower axis)
      (hh : B.upper axis ≤ hi) (hHi : hi ≤ A.upper axis) :
      (B.axisSlab axis lo hi).IsNestedIn A ∧ B.IsNestedIn (B.axisSlab axis lo hi) ∧
        ∀ j ≠ axis, (B.axisSlab axis lo hi).lower j = B.lower j ∧
          (B.axisSlab axis lo hi).upper j = B.upper j := by
    refine ⟨?_, ?_, fun j hj => by simp only [HalfOpenLatticeBox.axisSlab, Function.update_of_ne hj, and_self]⟩
    · intro j
      by_cases hj : j = axis
      · subst j
        simpa only [HalfOpenLatticeBox.axisSlab, Function.update_self] using
          And.intro hLo (And.intro (hl.trans (hBase.trans hh)) hHi)
      · simpa only [HalfOpenLatticeBox.axisSlab, Function.update_of_ne hj] using hB j
    · intro j
      by_cases hj : j = axis
      · subst j
        simpa only [HalfOpenLatticeBox.axisSlab, Function.update_self] using
          And.intro hl (And.intro hBase hh)
      · simpa only [HalfOpenLatticeBox.axisSlab, Function.update_of_ne hj, le_refl, true_and, and_true] using (hB j).2.1
  rcases hGap with hu | hl
  · let finish := B.upper axis + amount
    let E := B.axisSlab axis (B.lower axis) finish
    let T := B.axisSlab axis (B.upper axis) finish
    have hFinish : B.upper axis ≤ finish := le_add_of_nonneg_right hNonneg
    obtain ⟨hEA, hBE, hSame⟩ := hPair (B.lower axis) finish (hB axis).1 le_rfl hFinish (by
      dsimp only [finish]
      omega)
    have hDis : Disjoint B.finsetCells T.finsetCells := by
      simpa only [T, HalfOpenLatticeBox.axisSlab_eq_self] using
        B.axisSlab_finsetCells_disjoint axis (B.lower axis) (B.upper axis) finish
    have hSplit : B.finsetCells ∪ T.finsetCells = E.finsetCells := by
      simpa only [T, E, HalfOpenLatticeBox.axisSlab_eq_self] using
        B.axisSlab_finsetCells_split axis (B.lower axis) (B.upper axis) finish hBase hFinish
    have hPatch : E.finsetCells \ B.finsetCells = T.finsetCells := by
      rw [← hSplit, Finset.union_sdiff_cancel_left hDis]
    refine ⟨E, hEA, hBE, Or.inl ?_, hSame, hPatch.symm ▸ hFill (B.upper axis) finish (by simp [finish])⟩
    simp only [E, finish, HalfOpenLatticeBox.axisSlab, Function.update_self, sub_self,
      add_sub_cancel_left, and_self]
  · let start := B.lower axis - amount
    let E := B.axisSlab axis start (B.upper axis)
    let T := B.axisSlab axis start (B.lower axis)
    have hStart : start ≤ B.lower axis := sub_le_self _ hNonneg
    obtain ⟨hEA, hBE, hSame⟩ := hPair start (B.upper axis) (by dsimp only [start]; omega)
      hStart le_rfl (hB axis).2.2
    have hDis : Disjoint T.finsetCells B.finsetCells := by
      simpa only [T, HalfOpenLatticeBox.axisSlab_eq_self] using
        B.axisSlab_finsetCells_disjoint axis start (B.lower axis) (B.upper axis)
    have hSplit : T.finsetCells ∪ B.finsetCells = E.finsetCells := by
      simpa only [T, E, HalfOpenLatticeBox.axisSlab_eq_self] using
        B.axisSlab_finsetCells_split axis start (B.lower axis) (B.upper axis) hStart hBase
    have hPatch : E.finsetCells \ B.finsetCells = T.finsetCells := by
      rw [← hSplit, Finset.union_comm, Finset.union_sdiff_cancel_left hDis.symm]
    refine ⟨E, hEA, hBE, Or.inr ?_, hSame, hPatch.symm ▸ hFill start (B.lower axis) (by simp [start])⟩
    simp only [E, start, HalfOpenLatticeBox.axisSlab, Function.update_self, sub_self,
      sub_sub_cancel, and_self]

end ContinuousRectangleTilings
