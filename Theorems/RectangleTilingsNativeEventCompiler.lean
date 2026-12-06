import Theorems.RectangleTilingsAuxiliaryCutAtlasCover
import Theorems.RectangleTilingsSeparatedLiteralCohortConverter

/-! Compile the literal four-dimensional event from its common cut atlas. -/
set_option autoImplicit false
set_option maxHeartbeats 2400000
noncomputable section

namespace ContinuousRectangleTilings

/-- Early native auxiliary outlets and the late array bulk may be
compiled in one compressed atlas. Its positive auxiliary tiling gives
a uniformly bounded physical upper cover and hence an actual original
event at the prescribed cut and with separated outgoing supports. -/
theorem TwoAxisCondition.exists_separatedLiteralCohort_of_compressedAuxiliary_four
    {P : Finset (Box 4)} (hP : TwoAxisCondition P) (M : ℕ+)
    (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)) (gap : ℤ) (hGap : 0 ≤ gap) :
    ∃ lower upper : ℕ, 0 < lower ∧ 0 < upper ∧
      ∀ (c d period : ℕ+) (_hC : upper ≤ c) (_hD : upper ≤ d) (_hPeriod : (M : ℕ) ∣ (period : ℕ)),
      ∀ (i : Fin 4) (start cut : ℤ) (height : ℕ)
        (base input core arrays : Finset (Site 3)) (_coreCover : CohortCoreCover M lower core),
        start + (lower : ℤ) ≤ cut → cut + (upper : ℤ) ≤ start + (height : ℤ) →
        (M : ℕ) ∣ height → input ∪ core ⊆ base → Disjoint input core → arrays ⊆ input ∪ core →
        FiniteRegionTiling (ContinuousRectangleTilings.deleteAxisPalette P i) (base \ (input ∪ core)) →
        ∀ {S : Fin 3 → Finset ℤ} {keep count : ℕ}
          (C : ∀ j, FiniteCutCompression (S j) period keep) (small : Finset (Site 3)),
        small ⊆ (compressedCutAtlasCube period keep count).finsetCells →
        stretchRegion (fun j => (C j).stretch) small = (input ∪ core) \ arrays →
        FiniteRegionTiling (auxiliaryBarPalette M c d) small →
        let bound := (compressedCutAtlasCube period keep count).finsetCells.card
        ∃ (cover : AuxiliaryBasePrimitiveCover M upper bound ((input ∪ core) \ arrays))
          (exports : Fin cover.count → HalfOpenLatticeBox 4),
          let top := start + (height : ℤ)
          let ports := Finset.univ.biUnion fun t => (exports t).finsetCells
          (∀ t, let support := i.succAbove (cover.normal t)
            (exports t).lower support = (cover.box t).lower (cover.normal t) ∧
            (exports t).upper support = (cover.box t).upper (cover.normal t) ∧
            (exports t).upper i = top ∧
            ∀ j ≠ support, 0 < (exports t).upper j - (exports t).lower j ∧
              (exports t).upper j - (exports t).lower j ≤ (upper : ℤ)) ∧
          Pairwise (fun t s => Disjoint (exports t).finsetCells (exports s).finsetCells) ∧
          Pairwise (fun t s => (projectedLatticeBox (exports t) i).SeparatedBy
            (projectedLatticeBox (exports s) i) gap) ∧
          ports ⊆ literalTailRegion i cut top ((input ∪ core) \ arrays) ∧
          FiniteRegionTiling P (extrudedRegion i start height base \
            ((literalPrefixRegion i start cut input ∪ literalTailRegion i cut top arrays) ∪ ports)) ∧
          finiteRegionCharge P ports = finiteRegionCharge P (literalTailRegion i cut top ((input ∪ core) \ arrays)) := by
  obtain ⟨lower, upper, hl, hu, compile⟩ := hP.exists_positiveLiteralCohortConverter_separated_four M hM gap hGap
  refine ⟨lower, upper, hl, hu, ?_⟩
  intro c d period hc hd hPeriod i start cut height base input core arrays coreCover
    hBefore hAfter hHeight hFit hDisj hArray hExterior S keep count C small
    hInside hPhysical hAuxiliary bound
  obtain ⟨cover⟩ :=
    exists_auxiliaryPrimitiveCover_of_compressedTiling M c d period C upper hc hd hPeriod small hInside hAuxiliary
  let physical := cover.castRegion hPhysical
  obtain ⟨ports, details⟩ := compile i start cut height bound base input core arrays coreCover physical
    hBefore hAfter hHeight hFit hDisj hArray hExterior
  exact ⟨physical, ports, details⟩

end ContinuousRectangleTilings
