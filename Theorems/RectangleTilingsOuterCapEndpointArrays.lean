import Theorems.RectangleTilingsOuterCapArrays
import Theorems.RectangleTilingsOutsideArrayEndpoints

/-! Exact cap arrays chosen in a prescribed endpoint room. -/

set_option autoImplicit false
set_option maxHeartbeats 2800000
noncomputable section

namespace ContinuousRectangleTilings.ProjectedArray

variable {P : Finset (Box 4)}

/-- The charge catalogue and array count are fixed before the physical
endpoint room. The returned anchors are actual placements inside that
room, with the requested clearance; no independent clear room is chosen. -/
theorem exists_uniform_outerCapArrays_in_room (M : ℕ+) (movie : Fin 4)
    (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)) (N : ℕ) :
    ∃ K : ℕ, ∀ {ι : Type*} (B : HalfOpenLatticeBox 3) (I : Finset ι) (H : ι → HalfOpenLatticeBox 3),
      I.card ≤ N → (∀ p ∈ I, (H p).IsNestedIn B) →
      ((I : Set ι).PairwiseDisjoint (fun p => (H p).finsetCells)) →
      let V := B.finsetCells \ I.biUnion (fun p => (H p).finsetCells)
      finiteRegionCharge (deleteAxisPalette P movie) V = 0 →
      ∀ (scale gap height : ℕ) (O : HalfOpenLatticeBox 3), Nat.ModEq (M : ℕ) scale 1 →
      (∀ j, (footprintPackingWidth (M : ℕ) scale gap K : ℤ) ≤ O.upper j - O.lower j) →
      O.finsetCells ⊆ V →
      ∃ k ≤ K, ∃ a : Fin k → Atom P,
        let T := Finset.univ.biUnion (fun j => (arrayFootprint movie (a j) scale).finsetCells)
        (∀ j, (a j).height = height) ∧
        (∀ j t, O.lower t + (gap : ℤ) ≤ (arrayFootprint movie (a j) scale).lower t ∧
          (arrayFootprint movie (a j) scale).upper t + (gap : ℤ) ≤ O.upper t) ∧
        Pairwise (fun j k => (arrayFootprint movie (a j) scale).SeparatedBy
          (arrayFootprint movie (a k) scale) (gap : ℤ)) ∧
        T ⊆ O.finsetCells ∧ T ⊆ V ∧ FiniteRegionTiling (deleteAxisPalette P movie) T ∧
        finiteRegionCharge (periodPalette M) T = finiteRegionCharge (periodPalette M) V ∧
        finiteRegionCharge (periodPalette M) (V \ T) = 0 := by
  classical
  let alphabet := boxChargeCatalogueThree (periodPalette M) (M : ℕ)
  let sums := boundedChargeSumCatalogue alphabet N
  let catalogue := (alphabet.product sums).image (fun p => p.1 - p.2)
  obtain ⟨K, placement⟩ := exists_uniform_footprintCatalogue_placement M movie hM catalogue
  refine ⟨K, ?_⟩
  intro ι B I H hCount hNested hDisj V hZero scale gap height O hPhase hWide hO
  let e := I.equivFin.symm
  let old := I.biUnion fun p => (H p).finsetCells
  let ordered (j : Fin I.card) := H (e j).val
  have hOrder : Finset.univ.biUnion (fun j => (ordered j).finsetCells) = old := by
    ext u
    constructor
    · intro hu
      obtain ⟨j, _, hj⟩ := Finset.mem_biUnion.mp hu
      exact Finset.mem_biUnion.mpr ⟨(e j).val, (e j).property, hj⟩
    · intro hu
      obtain ⟨j, hj, hu⟩ := Finset.mem_biUnion.mp hu
      exact Finset.mem_biUnion.mpr ⟨e.symm ⟨j, hj⟩, Finset.mem_univ _, by
        simpa only [ordered, Equiv.apply_symm_apply] using hu⟩
  have hOrdered : (Set.univ : Set (Fin I.card)).PairwiseDisjoint (fun j => (ordered j).finsetCells) := by
    intro j _ k _ hn
    exact hDisj (e j).property (e k).property (fun he => hn (e.injective (Subtype.ext he)))
  have hOld : finiteRegionCharge (periodPalette M) old ∈ sums := by
    rw [← hOrder]
    exact (periodPalette_twoAxisCondition M).boxUnion_charge_mem_boundedCatalogue_three M M.pos
      (periodPalette_side_dvd M) hCount ordered hOrdered
  have hB : finiteRegionCharge (periodPalette M) B.finsetCells ∈ alphabet :=
    (periodPalette_twoAxisCondition M).latticeBoxCharge_mem_catalogue_three M M.pos (periodPalette_side_dvd M) B
  have hSub : old ⊆ B.finsetCells := Finset.biUnion_subset.mpr fun p hp => (hNested p hp).finsetCells_subset
  have hV : finiteRegionCharge (periodPalette M) V ∈ catalogue := by
    change finiteRegionCharge (periodPalette M) (B.finsetCells \ old) ∈ catalogue
    rw [finiteRegionCharge_sdiff_of_subset _ _ _ hSub]
    exact Finset.mem_image.mpr ⟨(finiteRegionCharge (periodPalette M) B.finsetCells,
      finiteRegionCharge (periodPalette M) old), Finset.mem_product.mpr ⟨hB, hOld⟩, rfl⟩
  obtain ⟨k, hk, a, hHeight, hMargin, hSep, hTile, hCharge⟩ := placement _ hV
    (periodCharge_mem_footprintIdeal_of_projected_zero M movie V hZero) scale gap height O hPhase hWide
  have hInside (j : Fin k) (t : Fin 3) :
      O.lower t ≤ (arrayFootprint movie (a j) scale).lower t ∧
        (arrayFootprint movie (a j) scale).upper t ≤ O.upper t := by
    have hh := hMargin j t
    have hg := Int.natCast_nonneg gap
    omega
  have hT : (Finset.univ.biUnion fun j => (arrayFootprint movie (a j) scale).finsetCells) ⊆ O.finsetCells := by
    apply Finset.biUnion_subset.mpr
    intro j _ u hu
    exact (O.mem_finsetCells_iff u).mpr fun t =>
      ⟨(hInside j t).1.trans (((arrayFootprint movie (a j) scale).mem_finsetCells_iff u).mp hu t).1,
        (((arrayFootprint movie (a j) scale).mem_finsetCells_iff u).mp hu t).2.trans_le (hInside j t).2⟩
  exact ⟨k, hk, a, hHeight, hMargin, hSep, hT, hT.trans hO, hTile, hCharge,
    networkOutput_complement_charge_zero M movie a hO hInside hCharge⟩

/-- Inner room clearance becomes the same literal clearance in any
containing endpoint strip, without moving a carrier anchor. -/
theorem arrayFootprint_margin_mono {movie : Fin 4} {scale gap : ℕ} {O Q : HalfOpenLatticeBox 3}
    (a : Atom P) (hO : O.IsNestedIn Q)
    (hMargin : ∀ j, O.lower j + (gap : ℤ) ≤ (arrayFootprint movie a scale).lower j ∧
      (arrayFootprint movie a scale).upper j + (gap : ℤ) ≤ O.upper j) :
    ∀ j, Q.lower j + (gap : ℤ) ≤ (arrayFootprint movie a scale).lower j ∧
      (arrayFootprint movie a scale).upper j + (gap : ℤ) ≤ Q.upper j := by
  intro j
  have ho := hO j
  have hm := hMargin j
  omega

theorem arrayFootprint_separated_of_room {movie : Fin 4} {scale gap : ℕ}
    {O Q : HalfOpenLatticeBox 3} (a : Atom P) (hApart : O.SeparatedBy Q 0)
    (hMargin : ∀ j, O.lower j + (gap : ℤ) ≤ (arrayFootprint movie a scale).lower j ∧
      (arrayFootprint movie a scale).upper j + (gap : ℤ) ≤ O.upper j) :
    (arrayFootprint movie a scale).SeparatedBy Q (gap : ℤ) := by
  obtain ⟨j, hj⟩ := hApart
  have hm := hMargin j
  exact ⟨j, hj.imp (fun hh => by omega) (fun hh => by omega)⟩

/-- A callback-ready version for the raw cap compiler: the prescribed
room itself is nested in the ambient box and avoids each old hole. All
clearances of the actual selected arrays are then derived, including
their clearance from those original holes. -/
theorem exists_uniform_outerCapArrays_in_clear_room (M : ℕ+) (movie : Fin 4)
    (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)) (N : ℕ) :
    ∃ K : ℕ, ∀ {ι : Type*} (B : HalfOpenLatticeBox 3) (I : Finset ι) (H : ι → HalfOpenLatticeBox 3),
      I.card ≤ N → (∀ p ∈ I, (H p).IsNestedIn B) →
      ((I : Set ι).PairwiseDisjoint (fun p => (H p).finsetCells)) →
      let V := B.finsetCells \ I.biUnion (fun p => (H p).finsetCells)
      finiteRegionCharge (deleteAxisPalette P movie) V = 0 →
      ∀ (scale gap height : ℕ) (O : HalfOpenLatticeBox 3), Nat.ModEq (M : ℕ) scale 1 →
      (∀ j, (footprintPackingWidth (M : ℕ) scale gap K : ℤ) ≤ O.upper j - O.lower j) →
      O.IsNestedIn B → (∀ p ∈ I, O.SeparatedBy (H p) 0) →
      ∃ k ≤ K, ∃ a : Fin k → Atom P,
        let T := Finset.univ.biUnion (fun j => (arrayFootprint movie (a j) scale).finsetCells)
        (∀ j, (a j).height = height) ∧
        (∀ j t, O.lower t + (gap : ℤ) ≤ (arrayFootprint movie (a j) scale).lower t ∧
          (arrayFootprint movie (a j) scale).upper t + (gap : ℤ) ≤ O.upper t) ∧
        (∀ j t, B.lower t + (gap : ℤ) ≤ (arrayFootprint movie (a j) scale).lower t ∧
          (arrayFootprint movie (a j) scale).upper t + (gap : ℤ) ≤ B.upper t) ∧
        Pairwise (fun j k => (arrayFootprint movie (a j) scale).SeparatedBy
          (arrayFootprint movie (a k) scale) (gap : ℤ)) ∧
        (∀ j p, p ∈ I → (arrayFootprint movie (a j) scale).SeparatedBy (H p) (gap : ℤ)) ∧
        T ⊆ O.finsetCells ∧ T ⊆ V ∧ FiniteRegionTiling (deleteAxisPalette P movie) T ∧
        finiteRegionCharge (periodPalette M) T = finiteRegionCharge (periodPalette M) V ∧
        finiteRegionCharge (periodPalette M) (V \ T) = 0 := by
  obtain ⟨K, chooseArrays⟩ := exists_uniform_outerCapArrays_in_room M movie hM N
  refine ⟨K, ?_⟩
  intro ι B I H hCount hNested hDisj V hZero scale gap height O hPhase hWide hONested hApart
  have hO : O.finsetCells ⊆ V := by
    intro u hu
    refine Finset.mem_sdiff.mpr ⟨hONested.finsetCells_subset hu, ?_⟩
    intro hv
    obtain ⟨p, hp, hv⟩ := Finset.mem_biUnion.mp hv
    exact Finset.disjoint_left.mp ((hApart p hp).disjoint_finsetCells le_rfl) hu hv
  obtain ⟨k, hk, a, hHeight, hMargin, hSep, hT, hV, hTile, hCharge, hZeroRest⟩ :=
    chooseArrays B I H hCount hNested hDisj hZero scale gap height O hPhase hWide hO
  exact ⟨k, hk, a, hHeight, hMargin, fun j => arrayFootprint_margin_mono (a j) hONested (hMargin j),
    hSep, fun j p hp => arrayFootprint_separated_of_room (a j) (hApart p hp) (hMargin j),
    hT, hV, hTile, hCharge, hZeroRest⟩

namespace ArrayBoundary

/-- A uniform height residue needs one actual endpoint cell: row zero
and the corresponding death column. This also applies to arrays whose
literal heights differ by multiples of the period. -/
theorem inputRoomSlots_of_room {movie : Fin 4} {scale : ℕ} (M : ℕ+)
    (A : ArrayBoundary P movie scale) (B O : HalfOpenLatticeBox 3) (width gap residue : ℕ)
    (hHeight : ∀ p ∈ A.carriers, A.height p % (M : ℕ) = residue)
    (hRow : O.IsNestedIn (arrayGridStrip B 0 width 0))
    (hCol : O.IsNestedIn (arrayGridStrip B 1 width (residue + 1)))
    (hMargin : ∀ p ∈ A.carriers, ∀ j,
      O.lower j + (gap : ℤ) ≤ (arrayFootprint movie (A.atom p) scale).lower j ∧
        (arrayFootprint movie (A.atom p) scale).upper j + (gap : ℤ) ≤ O.upper j) :
    A.InputRoomSlots M B width gap := by
  intro p hp j G hG
  rcases hG with rfl | rfl
  · exact arrayFootprint_margin_mono (A.atom p) hRow (hMargin p hp) j
  · rw [hHeight p hp]
    exact arrayFootprint_margin_mono (A.atom p) hCol (hMargin p hp) j

/-- A uniform cap-output residue fits its birth row and column zero in
one shared packing cell; the individual original-tile anchors are kept. -/
theorem outputRoomSlots_of_room {movie : Fin 4} {scale : ℕ} (M : ℕ+)
    (A : ArrayBoundary P movie scale) (B O : HalfOpenLatticeBox 3) (width gap residue : ℕ)
    (hHeight : ∀ p ∈ A.carriers, A.height p % (M : ℕ) = residue)
    (hRow : O.IsNestedIn (arrayGridStrip B 0 width (residue + 1)))
    (hCol : O.IsNestedIn (arrayGridStrip B 1 width 0))
    (hMargin : ∀ p ∈ A.carriers, ∀ j,
      O.lower j + (gap : ℤ) ≤ (arrayFootprint movie (A.atom p) scale).lower j ∧
        (arrayFootprint movie (A.atom p) scale).upper j + (gap : ℤ) ≤ O.upper j) :
    A.OutputRoomSlots M B width gap := by
  intro p hp j G hG
  rcases hG with rfl | rfl
  · rw [hHeight p hp]
    exact arrayFootprint_margin_mono (A.atom p) hRow (hMargin p hp) j
  · exact arrayFootprint_margin_mono (A.atom p) hCol (hMargin p hp) j

end ArrayBoundary

end ContinuousRectangleTilings.ProjectedArray
