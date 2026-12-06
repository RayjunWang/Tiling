import Theorems.RectangleTilingsGroupedArrayStreams

/-! Exact polynomial charges of the strip outlets and their reflections. -/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings.ProjectedArray

open scoped BigOperators

variable {P : Finset (Box 4)}

/-- Outlets from disjoint projected strips retain their literal supports
under reflection in the movie axis. Both sign orientations have zero
mapped array charge, even when the individual original charges are nonzero. -/
theorem mappedCharge_groupedArrayStripPorts_eq_zero {κ : Type*}
    (I : Finset κ) (C : κ → Finset (Site 3)) (ports : κ → Finset (Site 4))
    (M : ℕ+) (movie : Fin 4) (upper bound : ℕ) (top : ℤ)
    (hDis : (I : Set κ).PairwiseDisjoint C)
    (hData : ∀ q ∈ I, ports q = ∅ ∨ ∃ (k : ℤ) (U : Finset (Site 3)), U ⊆ C q ∧
      ∃ R : GroupedArrayTopExports P M movie upper bound k top U, ports q = R.region) :
    regionChargeToArrayLaurent P M movie (finiteRegionCharge P (I.biUnion ports)) = 0 ∧
    ∀ c : ℤ, regionChargeToArrayLaurent P M movie
      (finiteRegionCharge P (reflectRegion movie c (I.biUnion ports))) = 0 := by
  have support (q : κ) (hq : q ∈ I) (u : Site 4) (hu : u ∈ ports q) : movie.removeNth u ∈ C q := by
    rcases hData q hq with he | ⟨k, U, hU, R, hR⟩
    · simp [he] at hu
    · rw [hR] at hu
      exact hU ((mem_extrudedRegion _ _ _ _ _).mp (R.contained hu)).2.2
  have hApart : (I : Set κ).PairwiseDisjoint ports := by
    intro p hp q hq hn
    apply Finset.disjoint_left.mpr
    intro u hu hv
    exact Finset.disjoint_left.mp (hDis hp hq hn) (support p hp u hu) (support q hq u hv)
  have addCharge (U : κ → Finset (Site 4)) (hU : (I : Set κ).PairwiseDisjoint U)
      (hZ : ∀ q ∈ I, regionChargeToArrayLaurent P M movie (finiteRegionCharge P (U q)) = 0) :
      regionChargeToArrayLaurent P M movie (finiteRegionCharge P (I.biUnion U)) = 0 := by
    have hSum : finiteRegionCharge P (I.biUnion U) = ∑ q ∈ I, finiteRegionCharge P (U q) := by
      unfold finiteRegionCharge
      exact Finset.sum_biUnion hU
    rw [hSum, map_sum]
    exact Finset.sum_eq_zero hZ
  constructor
  · apply addCharge ports hApart
    intro q hq
    rcases hData q hq with he | ⟨_, _, _, R, hR⟩
    · simp [he, finiteRegionCharge]
    · rw [hR]
      exact R.mappedCharge_eq_zero
  · intro c
    rw [reflectRegion_biUnion]
    apply addCharge
    · intro p hp q hq hn
      exact reflectRegion_disjoint movie c (hApart hp hq hn)
    · intro q hq
      rcases hData q hq with he | ⟨_, _, _, R, hR⟩
      · simp [he, reflectRegion, finiteRegionCharge]
      · rw [hR]
        exact R.reflect_mappedCharge_eq_zero c

end ContinuousRectangleTilings.ProjectedArray

