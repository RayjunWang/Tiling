import Theorems.RectangleTilingsStartingCollarArrayCharge

/-! Trimming any collection of starting G inputs keeps the actual cohort charge. -/
set_option autoImplicit false
set_option maxHeartbeats 3400000
noncomputable section

namespace ContinuousRectangleTilings

open scoped BigOperators
open ProjectedArray

theorem finiteRegionCharge_biUnion_disjoint {d : ℕ} {κ : Type*}
    (P : Finset (Box d)) (I : Finset κ) (U : κ → Finset (Site d))
    (hPair : (I : Set κ).PairwiseDisjoint U) :
    finiteRegionCharge P (I.biUnion U) = ∑ i ∈ I, finiteRegionCharge P (U i) := by
  classical
  induction I using Finset.induction_on with
  | empty => simpa using (FiniteRegionTiling.empty P).charge_eq_zero
  | @insert i J hi ih =>
    have hJ : (J : Set κ).PairwiseDisjoint U := by
      intro _ ha _ hb hn
      exact hPair (Finset.mem_insert_of_mem ha) (Finset.mem_insert_of_mem hb) hn
    have hSplit : Disjoint (U i) (J.biUnion U) := by
      apply Finset.disjoint_left.mpr
      intro x hxi hxj
      obtain ⟨j, hj, h⟩ := Finset.mem_biUnion.mp hxj
      have hne : i ≠ j := fun eq => hi (eq.symm ▸ hj)
      exact Finset.disjoint_left.mp (hPair (Finset.mem_insert_self _ _) (Finset.mem_insert_of_mem hj) hne) hxi h
    rw [Finset.biUnion_insert, finiteRegionCharge_union _ _ _ hSplit, ih hJ, Finset.sum_insert hi]

theorem finiteRegionCharge_eq_of_ideal_le {d : ℕ} {P Q : Finset (Box d)}
    (hPQ : rectangleChargeIdeal P ≤ rectangleChargeIdeal Q)
    {U V : Finset (Site d)} (hUV : finiteRegionCharge P U = finiteRegionCharge P V) :
    finiteRegionCharge Q U = finiteRegionCharge Q V := by
  have read (S : Finset (Site d)) :
      Ideal.Quotient.factor hPQ (finiteRegionCharge P S) = finiteRegionCharge Q S := by
    simp only [finiteRegionCharge, map_sum, Ideal.Quotient.factor_mk]
  rw [← read U, ← read V, hUV]

/-- One literal cohort may have several starting collars and ordinary
F/G terminals. Replacing the collar inputs preserves its total phase
charge and its existing selected output inventory. -/
theorem StartingColumnCollar.family_trimmed_periodCharge_eq {κ : Type*}
    (M : ℕ+) (I : Finset κ) (U V : κ → Finset (Site 3))
    (hU : (I : Set κ).PairwiseDisjoint U) (hV : (I : Set κ).PairwiseDisjoint V)
    (hRead : ∀ t ∈ I, U t = V t ∨ ∃ C : StartingColumnCollar,
      U t = C.original.gTerminal ∧ V t = C.remainingG ∧
      (∀ k, (M : ℕ) ∣ C.collarWidth k) ∧
      C.footprintWidth 1 + C.collarWidth 0 ≤ C.carrierWidth 1 ∧
      C.footprintWidth 2 + C.collarWidth 1 ≤ C.carrierWidth 2) :
    finiteRegionCharge (periodPalette M) (I.biUnion V) = finiteRegionCharge (periodPalette M) (I.biUnion U) := by
  rw [finiteRegionCharge_biUnion_disjoint _ _ _ hV, finiteRegionCharge_biUnion_disjoint _ _ _ hU]
  apply Finset.sum_congr rfl
  intro t ht
  rcases hRead t ht with h | ⟨C, hu, hv, hP, hY, hZ⟩
  · rw [h]
  · rw [hu, hv, C.remainingG_periodCharge_eq M hP hY hZ]

/-- The projected original charge is preserved by the same exact cut
refinement, through the quotient map from the auxiliary period bars. -/
theorem StartingColumnCollar.family_trimmed_projectedCharge_eq {κ : Type*}
    {Q : Finset (Box 3)} (hQ : TwoAxisCondition Q) (M : ℕ+)
    (hM : ∀ R ∈ Q, ∀ j, (R j : ℕ) ∣ (M : ℕ))
    (I : Finset κ) (U V : κ → Finset (Site 3))
    (hU : (I : Set κ).PairwiseDisjoint U) (hV : (I : Set κ).PairwiseDisjoint V)
    (hRead : ∀ t ∈ I, U t = V t ∨ ∃ C : StartingColumnCollar,
      U t = C.original.gTerminal ∧ V t = C.remainingG ∧
      (∀ k, (M : ℕ) ∣ C.collarWidth k) ∧
      C.footprintWidth 1 + C.collarWidth 0 ≤ C.carrierWidth 1 ∧
      C.footprintWidth 2 + C.collarWidth 1 ≤ C.carrierWidth 2) :
    finiteRegionCharge Q (I.biUnion V) = finiteRegionCharge Q (I.biUnion U) :=
  finiteRegionCharge_eq_of_ideal_le (periodChargeIdeal_le_three hQ M hM)
    (family_trimmed_periodCharge_eq M I U V hU hV hRead)

end ContinuousRectangleTilings
