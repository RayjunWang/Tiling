import Theorems.RectangleTilingsEndpointAvoidance

/-! Choose a whole finite family of residue-correct cuts while retaining
prescribed levels and keeping every new pair apart. -/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

theorem exists_separatedPeriodicCutRoster {ι : Type} (I : Finset ι) (fixed : Finset ℤ)
    (start residue : ι → ℤ) (budget M gap : ℕ) (hCount : fixed.card + I.card ≤ budget) (hM : 0 < M) :
    ∃ cut : ι → ℤ,
      (∀ p ∈ I, start p ≤ cut p ∧ cut p < start p + (endpointAvoidanceWidth budget M gap : ℤ) ∧
        cut p ≡ residue p [ZMOD (M : ℤ)]) ∧
      (∀ p ∈ I, ∀ z ∈ fixed, (gap : ℤ) < |cut p - z|) ∧
      ((I : Set ι).Pairwise fun p q => (gap : ℤ) < |cut p - cut q|) := by
  classical
  induction I using Finset.induction_on with
  | empty => exact ⟨start, by simp, by simp, by simp⟩
  | insert p tail hpTail ih =>
      have hTailCount : fixed.card + tail.card ≤ budget :=
        (Nat.add_le_add_left (Finset.card_le_card (Finset.subset_insert _ _)) _).trans hCount
      obtain ⟨old, hOld, hFixed, hPairs⟩ := ih hTailCount
      let levels := fixed ∪ tail.image old
      have hLevels : levels.card ≤ budget :=
        (Finset.card_union_le _ _).trans ((Nat.add_le_add_left Finset.card_image_le _).trans hTailCount)
      obtain ⟨z, hzStart, hzEnd, hzPhase, hzClear⟩ :=
        exists_residueCorrect_avoiding_endpoints levels budget M gap (start p) (residue p) hLevels hM
      let cut (q : ι) := if q = p then z else old q
      have hNew : cut p = z := if_pos rfl
      have hUnchanged (q : ι) (hq : q ∈ tail) : cut q = old q := by
        have hne : q ≠ p := fun he => hpTail (he ▸ hq)
        exact if_neg hne
      refine ⟨cut, ?_, ?_, ?_⟩
      · intro q hq
        rcases Finset.mem_insert.mp hq with hq | hq
        · subst q
          rw [hNew]
          exact ⟨hzStart, hzEnd, hzPhase⟩
        · rw [hUnchanged q hq]
          exact hOld q hq
      · intro q hq x hx
        rcases Finset.mem_insert.mp hq with hq | hq
        · subst q
          rw [hNew]
          exact hzClear x (Finset.mem_union_left _ hx)
        · rw [hUnchanged q hq]
          exact hFixed q hq x hx
      · intro q hq r hr hne
        rcases Finset.mem_insert.mp hq with hq | hq <;> rcases Finset.mem_insert.mp hr with hr | hr
        · exact (hne (hq.trans hr.symm)).elim
        · subst q
          rw [hNew, hUnchanged r hr]
          exact hzClear _ (Finset.mem_union_right _ (Finset.mem_image_of_mem old hr))
        · subst r
          rw [hNew, hUnchanged q hq, abs_sub_comm]
          exact hzClear _ (Finset.mem_union_right _ (Finset.mem_image_of_mem old hq))
        · rw [hUnchanged q hq, hUnchanged r hr]
          exact hPairs hq hr hne

end ContinuousRectangleTilings
