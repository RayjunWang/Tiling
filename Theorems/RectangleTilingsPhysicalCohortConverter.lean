import Theorems.RectangleTilingsLiteralCohortConverter

/-! Physical input events, actual output arrays, and the literal converter. -/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings.ProjectedArray

/-- The chosen array footprints, with the actual input height and charge. -/
structure PhysicalCohortArrayPattern (P : Finset (Box 4)) (M : ℕ+) (i : Fin 4)
    (input : Finset (Site 3)) (O : HalfOpenLatticeBox 3) (scale gap front bound : ℕ) where
  count : ℕ
  count_le : count ≤ bound
  array : Fin count → Atom P
  height : ∀ j, (array j).height = front
  clearance : ∀ j t, O.lower t + (gap : ℤ) ≤ (arrayFootprint i (array j) scale).lower t ∧
    (arrayFootprint i (array j) scale).upper t + (gap : ℤ) ≤ O.upper t
  separated : ∀ j t, j ≠ t →
    (arrayFootprint i (array j) scale).SeparatedBy (arrayFootprint i (array t) scale) (gap : ℤ)
  positive : FiniteRegionTiling (deleteAxisPalette P i)
    (Finset.univ.biUnion fun j => (arrayFootprint i (array j) scale).finsetCells)
  periodCharge : finiteRegionCharge (periodPalette M)
      (Finset.univ.biUnion fun j => (arrayFootprint i (array j) scale).finsetCells) =
    finiteRegionCharge (periodPalette M) input

namespace PhysicalCohortArrayPattern

variable {P : Finset (Box 4)} {M : ℕ+} {i : Fin 4}
  {input : Finset (Site 3)} {O : HalfOpenLatticeBox 3} {scale gap front bound : ℕ}

def region (A : PhysicalCohortArrayPattern P M i input O scale gap front bound) : Finset (Site 3) :=
  Finset.univ.biUnion fun t => (arrayFootprint i (A.array t) scale).finsetCells

theorem region_subset_room (A : PhysicalCohortArrayPattern P M i input O scale gap front bound) :
    A.region ⊆ O.finsetCells := by
  intro u hu
  obtain ⟨j, _, hJ⟩ := Finset.mem_biUnion.mp hu
  have hg : (0 : ℤ) ≤ gap := Int.natCast_nonneg _
  apply (O.mem_finsetCells_iff u).mpr
  intro t
  have h := ((arrayFootprint i (A.array j) scale).mem_finsetCells_iff u).mp hJ t
  have h' := A.clearance j t
  omega

theorem complement_periodCharge_zero (A : PhysicalCohortArrayPattern P M i input O scale gap front bound)
    {N : Finset (Site 3)} (hON : O.finsetCells ⊆ N)
    (hDisj : Disjoint input N) (hCharge : finiteRegionCharge (periodPalette M) N = 0) :
    finiteRegionCharge (periodPalette M) ((input ∪ N) \ A.region) = 0 := by
  apply networkOutput_complement_charge_zero M i A.array (hON.trans Finset.subset_union_right)
  · intro t j
    have hg : (0 : ℤ) ≤ gap := Int.natCast_nonneg _
    have h := A.clearance t j
    omega
  · rw [finiteRegionCharge_union _ _ _ hDisj, hCharge, add_zero]
    exact A.periodCharge

theorem complement_auxiliaryCharge_zero (A : PhysicalCohortArrayPattern P M i input O scale gap front bound)
    {N : Finset (Site 3)} {width : ℕ} (core : CohortCoreCover M width N)
    (c d : ℕ+) (hcd : Nat.Coprime c d) (hON : O.finsetCells ⊆ N) (hDisj : Disjoint input N) :
    finiteRegionCharge (auxiliaryBarPalette M c d) ((input ∪ N) \ A.region) = 0 :=
  (auxiliaryBarPalette_zeroCharge_iff M c d hcd _).mpr
    (A.complement_periodCharge_zero hON hDisj (core.periodTiling M).charge_eq_zero)

end PhysicalCohortArrayPattern

/-- The actual physical event selects the output arrays using the
period-neutrality of the verified lower core pieces. -/
theorem exists_uniform_physicalCohortArrays_from_coreCover {P : Finset (Box 4)}
    (hP : TwoAxisCondition P) (M : ℕ+) (i : Fin 4)
    (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)) (maxPorts : ℕ) :
    ∃ K : ℕ, ∀ {ι : Type} (ports : Finset ι), ports.card ≤ maxPorts →
      ∀ (A : ι → OpenCornerArenas) (level : ι → ℤ) (len : ι → ℕ)
        (base : Finset (Site 3)) (start cut : ℤ) (height : ℕ),
      (∀ p ∈ ports, (A p).Partitions) →
      (ports : Set ι).PairwiseDisjoint (fun p => (A p).carrier.finsetCells) →
      (∀ p ∈ ports, finiteRegionCharge (deleteAxisPalette P i) (A p).carrier.finsetCells = 0) →
      (ports.biUnion (fun p => extrudedRegion i (level p) (len p) (A p).footprint.finsetCells) ⊆
        extrudedRegion i start height base) →
      finiteRegionCharge P (extrudedRegion i start height base \
        ports.biUnion (fun p => extrudedRegion i (level p) (len p) (A p).footprint.finsetCells)) = 0 →
      start < cut → cut < start + (height : ℤ) →
      let input := (openCornerEndpointTags ports level len cut).biUnion
        (fun t => ((A t.1).terminalBoxes t.2).finsetCells)
      ∀ (N : Finset (Site 3)) (width scale gap : ℕ) (O : HalfOpenLatticeBox 3),
        CohortCoreCover M width N → Disjoint input N → O.finsetCells ⊆ N →
        Nat.ModEq (M : ℕ) scale 1 →
        (∀ j, (footprintPackingWidth (M : ℕ) scale gap K : ℤ) ≤ O.upper j - O.lower j) →
        Nonempty (PhysicalCohortArrayPattern P M i input O scale gap (cut - start).toNat K) := by
  obtain ⟨K, hK⟩ := exists_uniform_physicalCohortOutputs hP M i hM maxPorts
  refine ⟨K, ?_⟩
  intro ι ports hCard A level len base start cut height hPart hDisj hQ hSub hz hL hR
  dsimp only
  intro N width scale gap O cover hSep hO hScale hFit
  have hCharge := (cover.periodTiling M).charge_eq_zero
  obtain ⟨k, hk, output, hType, hRoom, hApart, hTile, hOutputCharge, _⟩ :=
    hK ports hCard A level len base start cut height hPart hDisj hQ hSub hz hL hR N hSep hCharge
      scale gap O (hO.trans Finset.subset_union_right) hScale hFit
  exact ⟨⟨k, hk, output, hType, hRoom, hApart, hTile, hOutputCharge⟩⟩

/-- Select an actual array pattern and compile its supplied upper
cap complement. Both the lower core and the projected exterior are
filled in this theorem, with no cuts taken at the other event heights. -/
theorem exists_positive_physicalCohortConverter_from_patterns {P : Finset (Box 4)}
    (hP : TwoAxisCondition P) (M : ℕ+) (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)) :
    ∃ lower upper : ℕ, 0 < lower ∧ 0 < upper ∧
      ∀ (i : Fin 4) (start cut : ℤ) (height bound scale gap K : ℕ)
        (D input N : Finset (Site 3)) (O : HalfOpenLatticeBox 3),
        CohortCoreCover M lower N → start + (lower : ℤ) ≤ cut →
        cut + (upper : ℤ) ≤ start + (height : ℤ) →
        (M : ℕ) ∣ height → input ∪ N ⊆ D → Disjoint input N → O.finsetCells ⊆ N →
        FiniteRegionTiling (deleteAxisPalette P i) (D \ (input ∪ N)) →
        (∃ A : PhysicalCohortArrayPattern P M i input O scale gap (cut - start).toNat K,
          Nonempty (AuxiliaryBasePrimitiveCover M upper bound ((input ∪ N) \ A.region))) →
        ∃ A : PhysicalCohortArrayPattern P M i input O scale gap (cut - start).toNat K,
          ∃ cover : AuxiliaryBasePrimitiveCover M upper bound ((input ∪ N) \ A.region),
          ∃ Q : Fin cover.count → HalfOpenLatticeBox 4,
            let top := start + (height : ℤ)
            let ports := Finset.univ.biUnion fun t => (Q t).finsetCells
            (∀ t, let support := i.succAbove (cover.normal t)
              (Q t).lower support = (cover.box t).lower (cover.normal t) ∧
              (Q t).upper support = (cover.box t).upper (cover.normal t) ∧ (Q t).upper i = top) ∧
            Pairwise (fun t s => Disjoint (Q t).finsetCells (Q s).finsetCells) ∧
            FiniteRegionTiling P (extrudedRegion i start height D \
              ((literalPrefixRegion i start cut input ∪ literalTailRegion i cut top A.region) ∪ ports)) ∧
            finiteRegionCharge P ports = finiteRegionCharge P (literalTailRegion i cut top ((input ∪ N) \ A.region)) := by
  obtain ⟨L, U, hL, hU, hFill⟩ := hP.exists_positiveLiteralCohortConverter_threshold_four M hM
  refine ⟨L, U, hL, hU, ?_⟩
  intro i start cut height bound scale gap K D input N O core hF hR hDiv hFit hDisj hON hExt hCap
  obtain ⟨A, ⟨cover⟩⟩ := hCap
  have hOut : A.region ⊆ input ∪ N := A.region_subset_room.trans (hON.trans Finset.subset_union_right)
  obtain ⟨Q, hQ, hSep, _, hTile, hCharge⟩ :=
    hFill i start cut height bound D input N A.region core cover hF hR hDiv hFit hDisj hOut hExt
  exact ⟨A, cover, Q, fun t => ⟨(hQ t).1, (hQ t).2.1, (hQ t).2.2.1⟩, hSep, hTile, hCharge⟩

theorem physicalCohort_exterior_projectedCharge_zero {P : Finset (Box 4)}
    (hP : TwoAxisCondition P) (M : ℕ+) (i : Fin 4)
    (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ))
    (D F N : Finset (Site 3)) {width : ℕ} (core : CohortCoreCover M width N)
    (hSub : F ∪ N ⊆ D) (hDisj : Disjoint F N) (hInput : finiteRegionCharge (deleteAxisPalette P i) F = 0)
    (hArena : finiteRegionCharge (periodPalette M) D = 0) :
    finiteRegionCharge (deleteAxisPalette P i) (D \ (F ∪ N)) = 0 := by
  have hMP : ∀ R ∈ deleteAxisPalette P i, ∀ j, (R j : ℕ) ∣ (M : ℕ) := by
    intro R hR j
    obtain ⟨T, hT, rfl⟩ := Finset.mem_image.mp hR
    exact hM T hT (i.succAbove j)
  have hD := finiteRegionCharge_projected_zero_of_period_zero (hP.deleteAxisPalette i) M hMP D hArena
  have hN := finiteRegionCharge_projected_zero_of_period_zero (hP.deleteAxisPalette i) M hMP N
    (core.periodTiling M).charge_eq_zero
  rw [finiteRegionCharge_sdiff_of_subset _ _ _ hSub, hD, finiteRegionCharge_union _ _ _ hDisj, hInput, hN]
  simp

end ContinuousRectangleTilings.ProjectedArray

