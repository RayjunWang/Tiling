import Theorems.RectangleTilingsOpenCornerAbsorption
import Theorems.RectangleTilingsPrefixOutputArrays

/-! Positive array outputs from the actual F/G rectangles of an event. -/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings.ProjectedArray

open scoped BigOperators

theorem periodChargeIdeal_le_three {Q : Finset (Box 3)}
    (hQ : TwoAxisCondition Q) (M : ℕ+) (hM : ∀ R ∈ Q, ∀ j, (R j : ℕ) ∣ (M : ℕ)) :
    rectangleChargeIdeal (periodPalette M) ≤ rectangleChargeIdeal Q := by
  apply Ideal.span_le.mpr
  rintro f ⟨R, hR, rfl⟩
  obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hR
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  change rectangleCharge Q (fun k => (axisBar j M k : ℕ)) = 0
  rw [rectangleCharge_eq_prod]
  apply Finset.prod_eq_zero (Finset.mem_univ j)
  simpa only [axisBar_same] using hQ.singleAxisCharge_eq_zero j (M : ℕ) hM

theorem finiteRegionCharge_projected_zero_of_period_zero {Q : Finset (Box 3)}
    (hQ : TwoAxisCondition Q) (M : ℕ+) (hM : ∀ R ∈ Q, ∀ j, (R j : ℕ) ∣ (M : ℕ))
    (U : Finset (Site 3)) (h : finiteRegionCharge (periodPalette M) U = 0) :
    finiteRegionCharge Q U = 0 := by
  let p : LaurentRing 3 := ∑ u ∈ U, latticeMonomial u
  have h₁ : p ∈ rectangleChargeIdeal (periodPalette M) := by
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    simpa only [p, map_sum, finiteRegionCharge] using h
  have h₂ := (Ideal.Quotient.eq_zero_iff_mem).mpr ((periodChargeIdeal_le_three hQ M hM) h₁)
  simpa only [p, map_sum, finiteRegionCharge] using h₂

/-- Select actual output arrays for a literal interior endpoint. The
input cohort comes from the physical zero-charge condition. The neutral
network cells may have arbitrary volume. -/
theorem exists_uniform_physicalCohortOutputs {P : Finset (Box 4)} (hP : TwoAxisCondition P)
    (M : ℕ+) (i : Fin 4) (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)) (N : ℕ) :
    ∃ K : ℕ, ∀ {ι : Type} (ports : Finset ι), ports.card ≤ N →
      ∀ (A : ι → OpenCornerArenas) (level : ι → ℤ) (len : ι → ℕ)
        (base : Finset (Site 3)) (start z : ℤ) (height : ℕ),
      (∀ p ∈ ports, (A p).Partitions) →
      (ports : Set ι).PairwiseDisjoint (fun p => (A p).carrier.finsetCells) →
      (∀ p ∈ ports, finiteRegionCharge (deleteAxisPalette P i) (A p).carrier.finsetCells = 0) →
      (ports.biUnion (fun p => extrudedRegion i (level p) (len p) (A p).footprint.finsetCells) ⊆
        extrudedRegion i start height base) →
      finiteRegionCharge P (extrudedRegion i start height base \
        ports.biUnion (fun p => extrudedRegion i (level p) (len p) (A p).footprint.finsetCells)) = 0 →
      start < z → z < start + (height : ℤ) →
      let input := (openCornerEndpointTags ports level len z).biUnion
        (fun t => ((A t.1).terminalBoxes t.2).finsetCells)
      ∀ (network : Finset (Site 3)), Disjoint input network →
      finiteRegionCharge (periodPalette M) network = 0 →
      ∀ (scale g : ℕ) (O : HalfOpenLatticeBox 3), O.finsetCells ⊆ input ∪ network →
      Nat.ModEq (M : ℕ) scale 1 →
      (∀ j, (footprintPackingWidth (M : ℕ) scale g K : ℤ) ≤ O.upper j - O.lower j) →
      ∃ k ≤ K, ∃ output : Fin k → Atom P,
        (∀ j, (output j).height = (z - start).toNat) ∧
        (∀ j t, O.lower t + (g : ℤ) ≤ (arrayFootprint i (output j) scale).lower t ∧
          (arrayFootprint i (output j) scale).upper t + (g : ℤ) ≤ O.upper t) ∧
        (∀ j t, j ≠ t → (arrayFootprint i (output j) scale).SeparatedBy
          (arrayFootprint i (output t) scale) (g : ℤ)) ∧
        let U := Finset.univ.biUnion fun j => (arrayFootprint i (output j) scale).finsetCells
        FiniteRegionTiling (deleteAxisPalette P i) U ∧
        finiteRegionCharge (periodPalette M) U = finiteRegionCharge (periodPalette M) input ∧
        finiteRegionCharge (periodPalette M) ((input ∪ network) \ U) = 0 := by
  obtain ⟨K, hK⟩ := exists_uniform_networkOutput_arrays M i hM (N * 3)
  refine ⟨K, fun {ι} ports hCount A level len base start z height hPart hDis hCar hSub hZero h₁ h₂ => ?_⟩
  intro input network hd hNet scale g O hO hs hWide
  obtain ⟨n, hn, boxes, hboxes, hcover⟩ := openCornerEndpointTags_finiteCatalogue ports A level len z hPart hDis
  have hn' : n ≤ N * 3 := hn.trans (Nat.mul_le_mul_right 3 hCount)
  have hCo : finiteRegionCharge (deleteAxisPalette P i) input = 0 :=
    openCornerEndpointTags_projectedNeutral P i ports A level len base start z height
      hPart hDis hCar hSub hZero ⟨h₁, h₂⟩
  have hMP : ∀ R ∈ deleteAxisPalette P i, ∀ j, (R j : ℕ) ∣ (M : ℕ) := by
    intro R hR j
    obtain ⟨T, hT, rfl⟩ := Finset.mem_image.mp hR
    exact hM T hT (i.succAbove j)
  have hNet' := finiteRegionCharge_projected_zero_of_period_zero (hP.deleteAxisPalette i) M hMP network hNet
  let Z := input ∪ network
  have hCharge : finiteRegionCharge (periodPalette M) Z = finiteRegionCharge (periodPalette M) input := by
    change finiteRegionCharge (periodPalette M) (input ∪ network) = _
    rw [finiteRegionCharge_union _ _ _ hd, hNet, add_zero]
  have hProj : finiteRegionCharge (deleteAxisPalette P i) Z = 0 := by
    change finiteRegionCharge (deleteAxisPalette P i) (input ∪ network) = _
    rw [finiteRegionCharge_union _ _ _ hd, hNet', add_zero]
    exact hCo
  obtain ⟨k, hk, output, htypes, hclear, hsep, htile, hq⟩ := hK n hn' boxes hboxes Z
    (hCharge.trans (congrArg (finiteRegionCharge (periodPalette M)) hcover.symm)) hProj
    scale g (z - start).toNat O hs hWide
  have hroom (j : Fin k) (t : Fin 3) : O.lower t ≤ (arrayFootprint i (output j) scale).lower t ∧
      (arrayFootprint i (output j) scale).upper t ≤ O.upper t := by
    have h := hclear j t
    omega
  exact ⟨k, hk, output, htypes, hclear, hsep, htile, hq.trans hCharge,
    networkOutput_complement_charge_zero M i output hO hroom hq⟩

end ContinuousRectangleTilings.ProjectedArray
