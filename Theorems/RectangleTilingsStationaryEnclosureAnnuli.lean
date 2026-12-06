import Theorems.RectangleTilingsLargeHoleAnnulus
import Theorems.RectangleTilingsRawCentralPortClosure

/-! Independently tiled collars for charge-neutral stationary rods. -/
set_option autoImplicit false
set_option maxHeartbeats 2700000
noncomputable section

namespace ContinuousRectangleTilings

/-- A projected box is neutral as soon as one literal width is a
multiple of the common period. No alignment of the other endpoints is needed. -/
theorem TwoAxisCondition.latticeBoxCharge_zero_of_one_multiple_side_three
    {Q : Finset (Box 3)} (hQ : TwoAxisCondition Q) (M : ℕ)
    (hM : ∀ R ∈ Q, ∀ j, (R j : ℕ) ∣ M)
    (B : HalfOpenLatticeBox 3) (hB : ∀ j, B.lower j ≤ B.upper j)
    (i : Fin 3) (hi : (M : ℤ) ∣ B.upper i - B.lower i) :
    finiteRegionCharge Q B.finsetCells = 0 := by
  let n := latticeBoxSideLengths B
  have hCast : ((n i : ℕ) : ℤ) = B.upper i - B.lower i :=
    Int.toNat_of_nonneg (sub_nonneg.mpr (hB i))
  have hn : M ∣ n i := Int.natCast_dvd_natCast.mp (hCast.symm ▸ hi)
  have he := finiteRegionCharge_eq_boxFactorCharge Q B.lower n
  rw [runGeometryBox_sideLengths_eq _ hB] at he
  change finiteRegionCharge Q B.finsetCells = _ at he
  rw [he]
  apply Finset.prod_eq_zero (Finset.mem_univ i)
  obtain ⟨t, ht⟩ := geometricFactor_dvd_of_dvd (chargeCoordinate Q i : RectangleChargeRing Q) hn
  rw [intervalFactorCharge, ht, hQ.singleAxisCharge_eq_zero i M hM, zero_mul, mul_zero]

/-- Coarse enclosures can be removed from the late receiver grid.
Their independently tiled literal collars restore the exact raw holes
and let the late charge equation use only the coarse endpoints. -/
theorem TwoAxisCondition.exists_positiveStationaryEnclosureAnnuli_three
    {Q : Finset (Box 3)} (hQ : TwoAxisCondition Q) :
    ∃ threshold : ℕ, 0 < threshold ∧
    ∀ {ι : Type} (I : Finset ι) (outer raw : ι → HalfOpenLatticeBox 3)
      (base reserved : Finset (Site 3)),
      (∀ r ∈ I, (raw r).IsNestedIn (outer r)) →
      (∀ r ∈ I, (outer r).finsetCells ⊆ base \ reserved) →
      (I : Set ι).PairwiseDisjoint (fun r => (outer r).finsetCells) →
      (∀ r ∈ I, ∀ j, (threshold : ℤ) ≤ (raw r).upper j - (raw r).lower j) →
      (∀ r ∈ I, ∀ j, (raw r).lower j = (outer r).lower j ∨
        (threshold : ℤ) ≤ (raw r).lower j - (outer r).lower j) →
      (∀ r ∈ I, ∀ j, (raw r).upper j = (outer r).upper j ∨
        (threshold : ℤ) ≤ (outer r).upper j - (raw r).upper j) →
      (∀ r ∈ I, ∃ ax bx : Fin 3, ax ≠ bx ∧
        ((raw r).lower ax ≠ (outer r).lower ax ∨ (raw r).upper ax ≠ (outer r).upper ax) ∧
        ((raw r).lower bx ≠ (outer r).lower bx ∨ (raw r).upper bx ≠ (outer r).upper bx)) →
      (∀ r ∈ I, finiteRegionCharge Q (outer r).finsetCells = 0) →
      (∀ r ∈ I, finiteRegionCharge Q (raw r).finsetCells = 0) →
      let O := I.biUnion fun r => (outer r).finsetCells
      let H := I.biUnion fun r => (raw r).finsetCells
      let U := base \ (O ∪ reserved)
      let V := base \ (H ∪ reserved)
      FiniteRegionTiling Q (O \ H) ∧ finiteRegionCharge Q U = finiteRegionCharge Q V ∧
        (FiniteRegionTiling Q U → FiniteRegionTiling Q V) := by
  classical
  obtain ⟨threshold, hThreshold, solve⟩ := hQ.exists_largeHoleFiller_three
  refine ⟨threshold, hThreshold, ?_⟩
  intro ι I outer raw base reserved hNest hIn hDis hWidth hLower hUpper hTwo hO hH O H U V
  have hLocal (r : ι) (hr : r ∈ I) :
      FiniteRegionTiling Q ((outer r).finsetCells \ (raw r).finsetCells) := by
    apply solve _ _ (hNest r hr) (hWidth r hr) (hLower r hr) (hUpper r hr) (hTwo r hr)
    rw [finiteRegionCharge_sdiff_of_subset _ _ _ (hNest r hr).finsetCells_subset,
      hO r hr, hH r hr, sub_zero]
  have hOutside : O ⊆ base \ reserved := by
    intro x hx
    obtain ⟨r, hr, hx⟩ := Finset.mem_biUnion.mp hx
    exact hIn r hr hx
  have hHIn : H ⊆ O := by
    intro x hx
    obtain ⟨r, hr, hx⟩ := Finset.mem_biUnion.mp hx
    exact Finset.mem_biUnion.mpr ⟨r, hr, (hNest r hr).finsetCells_subset hx⟩
  have hTilesUnion : FiniteRegionTiling Q
      (I.biUnion fun r => (outer r).finsetCells \ (raw r).finsetCells) :=
    FiniteRegionTiling.biUnion I _ (fun r hr t ht hrt =>
      (hDis hr ht hrt).mono Finset.sdiff_subset Finset.sdiff_subset) hLocal
  have hExact : (I.biUnion fun r => (outer r).finsetCells \ (raw r).finsetCells) = O \ H := by
    ext x
    constructor
    · intro hx
      obtain ⟨r, hr, hx⟩ := Finset.mem_biUnion.mp hx
      obtain ⟨hx, hy⟩ := Finset.mem_sdiff.mp hx
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨r, hr, hx⟩, ?_⟩
      intro hh
      obtain ⟨t, ht, hh⟩ := Finset.mem_biUnion.mp hh
      by_cases hrt : r = t
      · exact hy (hrt ▸ hh)
      · exact Finset.disjoint_left.mp (hDis hr ht hrt) hx ((hNest t ht).finsetCells_subset hh)
    · intro hx
      obtain ⟨hx, hy⟩ := Finset.mem_sdiff.mp hx
      obtain ⟨r, hr, hx⟩ := Finset.mem_biUnion.mp hx
      exact Finset.mem_biUnion.mpr ⟨r, hr, Finset.mem_sdiff.mpr ⟨hx,
        fun hh => hy (Finset.mem_biUnion.mpr ⟨r, hr, hh⟩)⟩⟩
  rw [hExact] at hTilesUnion
  have hClear : Disjoint O reserved := Finset.disjoint_left.mpr
    fun x hx hy => (Finset.mem_sdiff.mp (hOutside hx)).2 hy
  have hJoin : Disjoint (O \ H) U := Finset.disjoint_left.mpr
    fun x hx hy => (Finset.mem_sdiff.mp hy).2 (Finset.mem_union_left _ (Finset.mem_sdiff.mp hx).1)
  have hCover : (O \ H) ∪ U = V := physical_ports_partition base O H reserved
    (hOutside.trans Finset.sdiff_subset) hHIn hClear
  refine ⟨hTilesUnion, ?_, ?_⟩
  · rw [← hCover, finiteRegionCharge_union _ _ _ hJoin, hTilesUnion.charge_eq_zero, zero_add]
  · intro hFill
    rw [← hCover]
    exact hTilesUnion.union hFill hJoin

end ContinuousRectangleTilings
