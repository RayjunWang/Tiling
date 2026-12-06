import Theorems.RectangleTilingsCapCollarAssembly

/-! Exact positive restoration of the disjoint interior stock kept
outside the cap's wide primitive chart. -/

set_option autoImplicit false
set_option maxHeartbeats 2200000

namespace ContinuousRectangleTilings

theorem finiteRegionTiling_extruded_disjointStock_difference
    {ι : Type} {P : Finset (Box 4)} (I : Finset ι) (stock reserved : ι → Finset (Site 3))
    (hApart : (I : Set ι).PairwiseDisjoint stock) (hInside : ∀ p ∈ I, reserved p ⊆ stock p)
    (movie : Fin 4) (start : ℤ) (height : ℕ)
    (hTile : ∀ p ∈ I, FiniteRegionTiling P (extrudedRegion movie start height (stock p \ reserved p))) :
    FiniteRegionTiling P (extrudedRegion movie start height (I.biUnion stock \ I.biUnion reserved)) := by
  classical
  let pieces (p : ι) := stock p \ reserved p
  have hRead : I.biUnion stock \ I.biUnion reserved = I.biUnion pieces := by
    ext x
    simp only [pieces, Finset.mem_sdiff, Finset.mem_biUnion]
    constructor
    · rintro ⟨⟨p, hp, hx⟩, hNo⟩
      exact ⟨p, hp, hx, fun h => hNo ⟨p, hp, h⟩⟩
    · rintro ⟨p, hp, hx, hNo⟩
      refine ⟨⟨p, hp, hx⟩, ?_⟩
      rintro ⟨q, hq, hq'⟩
      by_cases he : p = q
      · subst q
        exact hNo hq'
      · exact Finset.disjoint_left.mp (hApart hp hq he) hx (hInside q hq hq')
  rw [hRead, extrudedRegion_biUnion]
  exact FiniteRegionTiling.biUnion I (fun p => extrudedRegion movie start height (pieces p))
    (fun _ hp _ hq hn => extrudedRegion_disjoint _ _ _
      ((hApart hp hq hn).mono Finset.sdiff_subset Finset.sdiff_subset)) hTile


open ProjectedArray in
theorem capStock_corePeriod_and_restoration {ι : Type} {P : Finset (Box 4)}
    (M : ℕ+) (I : Finset ι) (base : Finset (Site 3)) (stock reserved : ι → Finset (Site 3))
    (hApart : (I : Set ι).PairwiseDisjoint stock) (hInside : ∀ p ∈ I, reserved p ⊆ stock p)
    (hBase : ∀ p ∈ I, stock p ⊆ base)
    (movie : Fin 4) (start : ℤ) (height : ℕ)
    (hCharge : finiteRegionCharge (periodPalette M) (base \ I.biUnion reserved) = 0)
    (hStock : ∀ p ∈ I, finiteRegionCharge (periodPalette M) (stock p \ reserved p) = 0)
    (hTile : ∀ p ∈ I, FiniteRegionTiling P (extrudedRegion movie start height (stock p \ reserved p))) :
    finiteRegionCharge (periodPalette M) (base \ I.biUnion stock) = 0 ∧
      FiniteRegionTiling P (extrudedRegion movie start height (I.biUnion stock \ I.biUnion reserved)) :=
  ⟨cap_core_projected_zero_of_neutral_collars (periodPalette_twoAxisCondition M) M (periodPalette_side_dvd M)
    I base stock reserved hInside hBase hApart hStock hCharge,
   finiteRegionTiling_extruded_disjointStock_difference I stock reserved hApart hInside movie start height hTile⟩

end ContinuousRectangleTilings

