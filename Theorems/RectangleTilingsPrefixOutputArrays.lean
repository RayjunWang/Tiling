import Theorems.RectangleTilingsPositiveFootprintPlacement

/-!
# Uniform positive outputs for projected-neutral prefix cohorts

The bound on the number of output arrays is fixed by the original palette,
the period and the count of terminal pieces, before choosing clearances or
the output room. Each footprint is individually projected-original tileable.
-/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings.ProjectedArray

open scoped BigOperators

variable {P : Finset (Box 4)}

/-- A bounded family of literal terminal boxes controls the charge of the
network region. Added neutral cells need no bound on their volume or side
lengths. The outputs have a common prescribed literal type. -/
theorem exists_uniform_networkOutput_arrays (M : ℕ+) (i : Fin 4)
    (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)) (N : ℕ) :
    ∃ K : ℕ, ∀ (n : ℕ), n ≤ N → ∀ (boxes : Fin n → HalfOpenLatticeBox 3),
      (Set.univ : Set (Fin n)).PairwiseDisjoint (fun j => (boxes j).finsetCells) →
      ∀ Z : Finset (Site 3),
      finiteRegionCharge (periodPalette M) Z =
          finiteRegionCharge (periodPalette M) (Finset.univ.biUnion fun j => (boxes j).finsetCells) →
      finiteRegionCharge (deleteAxisPalette P i) Z = 0 →
      ∀ (scale g h : ℕ) (O : HalfOpenLatticeBox 3), Nat.ModEq (M : ℕ) scale 1 →
      (∀ j, (footprintPackingWidth (M : ℕ) scale g K : ℤ) ≤ O.upper j - O.lower j) →
      ∃ k ≤ K, ∃ output : Fin k → Atom P,
        (∀ j, (output j).height = h) ∧
        (∀ j t, O.lower t + (g : ℤ) ≤ (arrayFootprint i (output j) scale).lower t ∧
          (arrayFootprint i (output j) scale).upper t + (g : ℤ) ≤ O.upper t) ∧
        (∀ j t, j ≠ t → (arrayFootprint i (output j) scale).SeparatedBy
          (arrayFootprint i (output t) scale) (g : ℤ)) ∧
        FiniteRegionTiling (deleteAxisPalette P i)
          (Finset.univ.biUnion fun j => (arrayFootprint i (output j) scale).finsetCells) ∧
        finiteRegionCharge (periodPalette M)
          (Finset.univ.biUnion fun j => (arrayFootprint i (output j) scale).finsetCells) =
          finiteRegionCharge (periodPalette M) Z := by
  let W := boundedChargeSumCatalogue (boxChargeCatalogueThree (periodPalette M) M) N
  obtain ⟨K, hK⟩ := exists_uniform_footprintCatalogue_placement M i hM W
  refine ⟨K, fun n hn boxes hdis Z hz hzero => ?_⟩
  have hq : finiteRegionCharge (periodPalette M) Z ∈ W := by
    rw [hz]
    exact (periodPalette_twoAxisCondition M).boxUnion_charge_mem_boundedCatalogue_three M M.pos
      (periodPalette_side_dvd M) hn boxes hdis
  exact hK _ hq (periodCharge_mem_footprintIdeal_of_projected_zero M i Z hzero)

/-- The actual output columns in a room inside the network leave an
upper-region cross-section of zero period-base charge. -/
theorem networkOutput_complement_charge_zero (M : ℕ+) (i : Fin 4)
    {k scale : ℕ} (output : Fin k → Atom P) {O : HalfOpenLatticeBox 3} {Z : Finset (Site 3)}
    (hO : O.finsetCells ⊆ Z)
    (hroom : ∀ j t, O.lower t ≤ (arrayFootprint i (output j) scale).lower t ∧
      (arrayFootprint i (output j) scale).upper t ≤ O.upper t)
    (hcharge : finiteRegionCharge (periodPalette M)
      (Finset.univ.biUnion fun j => (arrayFootprint i (output j) scale).finsetCells) =
        finiteRegionCharge (periodPalette M) Z) :
    finiteRegionCharge (periodPalette M)
      (Z \ (Finset.univ.biUnion fun j => (arrayFootprint i (output j) scale).finsetCells)) = 0 := by
  let T := Finset.univ.biUnion fun j => (arrayFootprint i (output j) scale).finsetCells
  change finiteRegionCharge (periodPalette M) (Z \ T) = 0
  have ht : T ⊆ Z := by
    intro u hu
    obtain ⟨j, _, hj⟩ := Finset.mem_biUnion.mp hu
    apply hO
    apply (O.mem_finsetCells_iff u).mpr
    intro t
    have hp := ((arrayFootprint i (output j) scale).mem_finsetCells_iff u).mp hj t
    exact ⟨(hroom j t).1.trans hp.1, hp.2.trans_le (hroom j t).2⟩
  have hsum := finiteRegionCharge_union (periodPalette M) (Z \ T) T Finset.sdiff_disjoint
  rw [Finset.sdiff_union_of_subset ht, hcharge] at hsum
  exact add_right_cancel (hsum.symm.trans (zero_add _).symm)

end ContinuousRectangleTilings.ProjectedArray
