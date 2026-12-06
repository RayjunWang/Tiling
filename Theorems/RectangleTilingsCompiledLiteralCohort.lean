import Theorems.RectangleTilingsNativeEventCompiler
import Theorems.RectangleTilingsLiteralMoviePortsUnion

/-! Keep the actual array row and literal outgoing ports of a compiled cohort. -/
set_option autoImplicit false
set_option maxHeartbeats 2400000
noncomputable section

namespace ContinuousRectangleTilings

open ProjectedArray

/-- A literal cohort piece before its open top ports are recoded.
The `arena` can be precisely the physical input union the network
core, since the projected exterior is assembled separately. -/
structure CompiledLiteralCohort (P : Finset (Box 4)) (M : ℕ+) (movie : Fin 4)
    (scale upper bound : ℕ) (start cut : ℤ) (height : ℕ) (arena input : Finset (Site 3))
    {n : ℕ} (a : Fin n → Atom P) where
  cutFits : start ≤ cut ∧ cut ≤ start + (height : ℤ)
  inputFits : input ⊆ arena
  arrayFits : arrayRowBase movie scale a ⊆ arena
  arrayHeight : ∀ j, (a j).height = (cut - start).toNat
  arrayDisjoint : Pairwise fun j k => Disjoint (arrayFootprint movie (a j) scale).finsetCells
    (arrayFootprint movie (a k) scale).finsetCells
  exports : GroupedArrayTopExports P M movie upper bound cut (start + (height : ℤ))
    (arena \ arrayRowBase movie scale a)
  positive : FiniteRegionTiling P (extrudedRegion movie start height arena \
    ((literalPrefixRegion movie start cut input ∪
      literalTailRegion movie cut (start + (height : ℤ)) (arrayRowBase movie scale a)) ∪ exports.region))

/-- The compressed auxiliary cap's actual cover feeds the literal
converter. The row and grouped ports immediately have their movie
interfaces, including the separate support normal of every port. -/
theorem TwoAxisCondition.exists_compiledLiteralCohort_four {P : Finset (Box 4)}
    (hP : TwoAxisCondition P) (M : ℕ+) (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ))
    (G : ℤ) (hG : 0 ≤ G) :
    ∃ lower upper : ℕ, 0 < lower ∧ 0 < upper ∧
    ∀ (movie : Fin 4) (start cut : ℤ) (height scale bound : ℕ)
      (input core : Finset (Site 3)) (_C : CohortCoreCover M lower core)
      {n : ℕ} (a : Fin n → Atom P),
      let arrays := arrayRowBase movie scale a
      let arena := input ∪ core
      start + (lower : ℤ) ≤ cut → cut + (upper : ℤ) ≤ start + (height : ℤ) →
      (M : ℕ) ∣ height → Disjoint input core → arrays ⊆ arena →
      (∀ j, (a j).height = (cut - start).toNat) →
      (Pairwise fun j k => Disjoint (arrayFootprint movie (a j) scale).finsetCells
        (arrayFootprint movie (a k) scale).finsetCells) →
      AuxiliaryBasePrimitiveCover M upper bound (arena \ arrays) →
      ∃ X : CompiledLiteralCohort P M movie scale upper bound start cut height arena input a,
        Pairwise fun t s => (projectedLatticeBox (X.exports.box t) movie).SeparatedBy
          (projectedLatticeBox (X.exports.box s) movie) G := by
  obtain ⟨lower, upper, hL, hU, solve⟩ := hP.exists_positiveLiteralCohortConverter_separated_four M hM G hG
  refine ⟨lower, upper, hL, hU, ?_⟩
  intro movie start cut height scale bound input core C n a arrays arena hStart hFinish hPeriod
    hDis hArray hHeights hDisj cover
  have hEmpty : FiniteRegionTiling (ContinuousRectangleTilings.deleteAxisPalette P movie) (arena \ (input ∪ core)) := by
    simpa only [arena, Finset.sdiff_self] using
      FiniteRegionTiling.empty (ContinuousRectangleTilings.deleteAxisPalette P movie)
  obtain ⟨boxes, hBoxes, hPair, hSeparate, hSub, hTile, hCharge⟩ :=
    solve movie start cut height bound arena input core arrays C cover hStart hFinish hPeriod
      Finset.Subset.rfl hDis hArray hEmpty
  let X : GroupedArrayTopExports P M movie upper bound cut (start + (height : ℤ)) (arena \ arrays) :=
    ⟨cover, boxes, hBoxes, hPair, hSub, hCharge⟩
  exact ⟨⟨⟨by have h := Int.natCast_nonneg lower; omega, by have h := Int.natCast_nonneg upper; omega⟩,
    Finset.subset_union_left, hArray, hHeights, hDisj, X, hTile⟩, hSeparate⟩

end ContinuousRectangleTilings
