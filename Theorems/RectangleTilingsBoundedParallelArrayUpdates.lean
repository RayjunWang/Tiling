import Theorems.RectangleTilingsPositiveParallelArrayMovie

/-! Bound the number of simultaneous updates before choosing lanes. -/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings.ProjectedArray

variable {P : Finset (Box 4)}

theorem HeightGroupedArrayTrace.exists_bounded_parallel_updates
    {M : ℕ+} {i : Fin 4} {s t : Multiset (Atom P)} {length count height : ℕ}
    (h : HeightGroupedArrayTrace M i length count height s t) :
    ∃ U : Multiset (Atom P), U.card ≤ length ∧
      (∀ a ∈ U, a.height < (M : ℕ)) ∧
      inventoryCharge M i (s.map (Atom.heightResidue M)) +
        inventoryCharge M i (U.map (fun a => (heightUpdate i a).heightResidue M)) =
      inventoryCharge M i (t.map (Atom.heightResidue M)) + inventoryCharge M i U := by
  induction h with
  | nil => exact ⟨0, by simp, by simp, by simp⟩
  | append _ step ih =>
    obtain ⟨U, hCard, hBound, hU⟩ := ih
    cases step with
    | birth context row k hk hZero =>
      refine ⟨U, hCard.trans (Nat.le_succ _), hBound, ?_⟩
      rw [Multiset.map_add, map_add, neutralRow_heightResidue M i row k hk hZero, add_zero]
      exact hU
    | death context row k hk hZero =>
      refine ⟨U, hCard.trans (Nat.le_succ _), hBound, ?_⟩
      rw [Multiset.map_add, map_add, neutralRow_heightResidue M i row k hk hZero, add_zero] at hU
      exact hU
    | upward context a =>
      let b := a.heightResidue M
      refine ⟨U + {b}, ?_, ?_, ?_⟩
      · simpa only [Multiset.card_add, Multiset.card_singleton] using Nat.add_le_add_right hCard 1
      · intro p hp
        rw [Multiset.mem_add, Multiset.mem_singleton] at hp
        rcases hp with hp | rfl
        · exact hBound p hp
        · exact Nat.mod_lt _ M.pos
      · simp only [Multiset.map_add, Multiset.map_singleton, map_add, b] at hU ⊢
        rw [← Atom.heightResidue_update]
        linear_combination hU

theorem inverseInventory_card_le (M : ℕ+) (i : Fin 4) (U : Multiset (Atom P)) :
    (inverseInventory M i U).card ≤ (M : ℕ) * U.card := by
  have hRow (a : Atom P) : (inverseRow M i a 0).card ≤ (M : ℕ) := by
    unfold inverseRow
    rw [Multiset.card_map]
    exact Finset.card_erase_le.trans ((Finset.card_range _).le.trans (Nat.div_le_self _ _))
  induction U using Multiset.induction_on with
  | empty => simp [inverseInventory]
  | cons a U ih =>
    rw [inverseInventory, Multiset.cons_bind, Multiset.card_add, ← inverseInventory, Multiset.card_cons, Nat.mul_succ]
    exact (Nat.add_le_add (hRow a) ih).trans_eq (Nat.add_comm _ _)

end ContinuousRectangleTilings.ProjectedArray

