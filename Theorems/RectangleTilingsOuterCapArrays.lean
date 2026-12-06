import Theorems.RectangleTilingsClearRoom
import Theorems.RectangleTilingsPrefixOutputArrays

/-! Select the actual positive array inventory for the arbitrary-height cap. -/

set_option autoImplicit false
set_option maxHeartbeats 2300000
noncomputable section

namespace ContinuousRectangleTilings.ProjectedArray

variable {P : Finset (Box 4)}

/-- A cap's punctured base has an exact bounded charge catalogue. A
protected room then holds original-array columns with that same charge.
The count bound is independent of the physical dimensions and cap height. -/
theorem exists_uniform_outerCapArrays (M : ℕ+) (i : Fin 4)
    (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)) (N : ℕ) :
    ∃ K : ℕ, ∀ {ι : Type*} (B : HalfOpenLatticeBox 3) (I : Finset ι) (H : ι → HalfOpenLatticeBox 3),
      I.card ≤ N → (∀ p ∈ I, (H p).IsNestedIn B) →
      ((I : Set ι).PairwiseDisjoint (fun p => (H p).finsetCells)) →
      let V := B.finsetCells \ I.biUnion (fun p => (H p).finsetCells)
      finiteRegionCharge (deleteAxisPalette P i) V = 0 →
      ∀ (scale bound gap margin height : ℕ), Nat.ModEq (M : ℕ) scale 1 →
      (∀ p ∈ I, ∃ j, (H p).upper j - (H p).lower j ≤ (bound : ℤ)) →
      (∀ j, ((((N + 1) * (footprintPackingWidth (M : ℕ) scale gap K + bound + 2 * gap) +
        2 * margin : ℕ)) : ℤ) ≤ B.upper j - B.lower j) →
      ∃ k ≤ K, ∃ a : Fin k → Atom P,
        let T := Finset.univ.biUnion (fun j => (arrayFootprint i (a j) scale).finsetCells)
        (∀ j, (a j).height = height) ∧
        (∀ j t, B.lower t + (margin : ℤ) ≤ (arrayFootprint i (a j) scale).lower t ∧
          (arrayFootprint i (a j) scale).upper t + (margin : ℤ) ≤ B.upper t) ∧
        (∀ j k, j ≠ k → (arrayFootprint i (a j) scale).SeparatedBy (arrayFootprint i (a k) scale) (gap : ℤ)) ∧
        (∀ j p, p ∈ I → (arrayFootprint i (a j) scale).SeparatedBy (H p) (gap : ℤ)) ∧
        T ⊆ V ∧ FiniteRegionTiling (deleteAxisPalette P i) T ∧
        finiteRegionCharge (periodPalette M) T = finiteRegionCharge (periodPalette M) V ∧
        finiteRegionCharge (periodPalette M) (V \ T) = 0 := by
  classical
  let alphabet := boxChargeCatalogueThree (periodPalette M) (M : ℕ)
  let sums := boundedChargeSumCatalogue alphabet N
  let catalogue := (alphabet.product sums).image (fun p => p.1 - p.2)
  obtain ⟨K, placement⟩ := exists_uniform_footprintCatalogue_placement M i hM catalogue
  refine ⟨K, ?_⟩
  intro ι B I H hCount hNested hDisj V hZero scale bound gap margin height ha hSmall hWide
  let e := I.equivFin.symm
  let T₀ := I.biUnion (fun p => (H p).finsetCells)
  let ordered (j : Fin I.card) := H (e j).val
  have hOrder : Finset.univ.biUnion (fun j => (ordered j).finsetCells) = T₀ := by
    ext u
    constructor
    · intro hu
      obtain ⟨j, _, hu⟩ := Finset.mem_biUnion.mp hu
      exact Finset.mem_biUnion.mpr ⟨(e j).val, (e j).property, hu⟩
    · intro hu
      obtain ⟨p, hp, hu⟩ := Finset.mem_biUnion.mp hu
      refine Finset.mem_biUnion.mpr ⟨e.symm ⟨p, hp⟩, Finset.mem_univ _, ?_⟩
      simpa only [ordered, Equiv.apply_symm_apply] using hu
  have hOrdered : (Set.univ : Set (Fin I.card)).PairwiseDisjoint (fun j => (ordered j).finsetCells) := by
    intro j _ k _ hne
    exact hDisj (e j).property (e k).property (fun h => hne (e.injective (Subtype.ext h)))
  have hOld : finiteRegionCharge (periodPalette M) T₀ ∈ sums := by
    rw [← hOrder]
    exact (periodPalette_twoAxisCondition M).boxUnion_charge_mem_boundedCatalogue_three M M.pos
      (periodPalette_side_dvd M) hCount ordered hOrdered
  have hB : finiteRegionCharge (periodPalette M) B.finsetCells ∈ alphabet :=
    (periodPalette_twoAxisCondition M).latticeBoxCharge_mem_catalogue_three M M.pos (periodPalette_side_dvd M) B
  have hSub : T₀ ⊆ B.finsetCells := Finset.biUnion_subset.mpr fun p hp => (hNested p hp).finsetCells_subset
  have hV : finiteRegionCharge (periodPalette M) V ∈ catalogue := by
    change finiteRegionCharge (periodPalette M) (B.finsetCells \ T₀) ∈ catalogue
    rw [finiteRegionCharge_sdiff_of_subset _ _ _ hSub]
    exact Finset.mem_image.mpr ⟨(finiteRegionCharge (periodPalette M) B.finsetCells,
      finiteRegionCharge (periodPalette M) T₀), Finset.mem_product.mpr ⟨hB, hOld⟩, rfl⟩
  let side := footprintPackingWidth (M : ℕ) scale gap K
  have hRoomWidth (j : Fin 3) :
      ((((I.card + 1) * (side + bound + 2 * gap) + 2 * margin : ℕ)) : ℤ) ≤ B.upper j - B.lower j :=
    (Int.ofNat_le.mpr (Nat.add_le_add_right (Nat.mul_le_mul_right _ (Nat.succ_le_succ hCount)) _)).trans (hWide j)
  obtain ⟨O, hSide, hMargin, hAvoid⟩ := exists_clearRoom_of_bounded_side B I H bound side gap margin hSmall hRoomWidth
  have hO : O.IsNestedIn B := by
    intro k
    obtain ⟨hl, hu⟩ := hMargin k
    have hs := hSide k
    omega
  have hFree : O.finsetCells ⊆ V := by
    intro u hu
    refine Finset.mem_sdiff.mpr ⟨hO.finsetCells_subset hu, ?_⟩
    intro hv
    obtain ⟨p, hp, hv⟩ := Finset.mem_biUnion.mp hv
    exact Finset.disjoint_left.mp ((hAvoid p hp).disjoint_finsetCells (Int.natCast_nonneg _)) hu hv
  obtain ⟨k, hk, a, hType, hGap, hSep, hTile, hCharge⟩ := placement _ hV
    (periodCharge_mem_footprintIdeal_of_projected_zero M i V hZero) scale gap height O ha
    (fun j => (hSide j).ge)
  have hArrayNested (j : Fin k) : (arrayFootprint i (a j) scale).IsNestedIn O := by
    intro t
    obtain ⟨hl, hu⟩ := hGap j t
    exact ⟨by omega, arrayFootprint_ordered i (a j) scale t, by omega⟩
  refine ⟨k, hk, a, hType, ?_, hSep, ?_, ?_, hTile, hCharge,
    networkOutput_complement_charge_zero M i a hFree
      (fun j t => ⟨(hArrayNested j t).1, (hArrayNested j t).2.2⟩) hCharge⟩
  · intro j t
    obtain ⟨hl, hu⟩ := hMargin t
    exact ⟨hl.trans (hArrayNested j t).1, by have hh := (hArrayNested j t).2.2; omega⟩
  · intro j p hp
    obtain ⟨t, h⟩ := hAvoid p hp
    obtain ⟨hl, _, hu⟩ := hArrayNested j t
    exact ⟨t, h.imp (fun h => by omega) (fun h => by omega)⟩
  · exact Finset.biUnion_subset.mpr fun j _ => (hArrayNested j).finsetCells_subset.trans hFree

end ContinuousRectangleTilings.ProjectedArray
