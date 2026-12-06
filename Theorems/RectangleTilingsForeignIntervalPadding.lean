import Theorems.RectangleTilingsForeignPaddedAxes

/-! Join an exact collar on either or both sides of one axis. This lets
a foreign carrier absorb a positive narrow gap all the way to a wall. -/

set_option autoImplicit false
set_option maxHeartbeats 1100000

namespace ContinuousRectangleTilings

theorem TwoAxisCondition.exists_exact_interval_padding_four
    {P : Finset (Box 4)} (hP : TwoAxisCondition P) (M : ℕ+)
    (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)) :
    ∃ C : ℕ, ∀ (B : HalfOpenLatticeBox 4) (axis : Fin 4) (lo hi : ℤ),
      lo ≤ B.lower axis → B.lower axis ≤ B.upper axis → B.upper axis ≤ hi →
      (lo = B.lower axis ∨ (C : ℤ) ≤ B.lower axis - lo) →
      (hi = B.upper axis ∨ (C : ℤ) ≤ hi - B.upper axis) →
      (∀ j ≠ axis, (C : ℤ) ≤ B.upper j - B.lower j) →
      (∃ p q : Fin 4, p ≠ q ∧ p ≠ axis ∧ q ≠ axis ∧
        (M : ℤ) ∣ B.upper p - B.lower p ∧ (M : ℤ) ∣ B.upper q - B.lower q) →
      FiniteRegionTiling P ((B.axisSlab axis lo hi).finsetCells \ B.finsetCells) := by
  obtain ⟨C, fill⟩ := exists_twoPeriodicBoxTiling_threshold_four hP M hM
  refine ⟨C, ?_⟩
  intro B axis lo hi hlo hb hhi hlBudget hhBudget hWidth hPeriod
  let L := (B.axisSlab axis lo (B.lower axis)).finsetCells
  let R := (B.axisSlab axis (B.upper axis) hi).finsetCells
  let E := (B.axisSlab axis lo hi).finsetCells
  have hFill (a b : ℤ) (h : a = b ∨ (C : ℤ) ≤ b - a) :
      FiniteRegionTiling P (B.axisSlab axis a b).finsetCells := by
    rcases h with h | h
    · subst b
      have hz : (B.axisSlab axis a a).finsetCells = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro u hu
        obtain ⟨hl, hh, _⟩ := (B.mem_axisSlab_finsetCells axis a a u).mp hu
        exact hh.not_ge hl
      rw [hz]
      exact FiniteRegionTiling.empty P
    · apply fill
      · intro j
        by_cases hj : j = axis
        · subst j
          simpa only [HalfOpenLatticeBox.axisSlab, Function.update_self] using h
        · simpa only [HalfOpenLatticeBox.axisSlab, Function.update_of_ne hj] using hWidth j hj
      obtain ⟨p, q, hpq, hp, hq, hpd, hqd⟩ := hPeriod
      exact ⟨p, q, hpq, by simpa only [HalfOpenLatticeBox.axisSlab, Function.update_of_ne hp] using hpd,
        by simpa only [HalfOpenLatticeBox.axisSlab, Function.update_of_ne hq] using hqd⟩
  have hLD : Disjoint L B.finsetCells := by
    simpa only [L, HalfOpenLatticeBox.axisSlab_eq_self] using
      B.axisSlab_finsetCells_disjoint axis lo (B.lower axis) (B.upper axis)
  have hDR : Disjoint B.finsetCells R := by
    simpa only [R, HalfOpenLatticeBox.axisSlab_eq_self] using
      B.axisSlab_finsetCells_disjoint axis (B.lower axis) (B.upper axis) hi
  have hLR : Disjoint L R := by
    apply Finset.disjoint_left.mpr
    intro u hl hr
    have hl' := (B.mem_axisSlab_finsetCells axis lo (B.lower axis) u).mp hl
    have hr' := (B.mem_axisSlab_finsetCells axis (B.upper axis) hi u).mp hr
    exact hl'.2.1.not_ge (hb.trans hr'.1)
  have hSplitL : L ∪ B.finsetCells = (B.axisSlab axis lo (B.upper axis)).finsetCells := by
    simpa only [L, HalfOpenLatticeBox.axisSlab_eq_self] using
      B.axisSlab_finsetCells_split axis lo (B.lower axis) (B.upper axis) hlo hb
  have hSplit : (L ∪ B.finsetCells) ∪ R = E := by
    rw [hSplitL]
    exact B.axisSlab_finsetCells_split axis lo (B.upper axis) hi (hlo.trans hb) hhi
  have hCover : E \ B.finsetCells = L ∪ R := by
    rw [← hSplit, Finset.union_comm L B.finsetCells, Finset.union_assoc]
    exact Finset.union_sdiff_cancel_left (Finset.disjoint_union_right.mpr ⟨hLD.symm, hDR⟩)
  have left : FiniteRegionTiling P L := hFill lo (B.lower axis) hlBudget
  have right : FiniteRegionTiling P R :=
    hFill (B.upper axis) hi (hhBudget.imp Eq.symm id)
  exact hCover.symm ▸ left.union right hLR

end ContinuousRectangleTilings
