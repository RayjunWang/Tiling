import Theorems.RectangleTilingsCapLookaheadBox
import Theorems.RectangleTilingsStationaryCollarExports
import Theorems.RectangleTilingsChronologicalArrayMovie
import Theorems.RectangleTilingsOuterCapArrayStage

/-! Positive restoration of the cap's periodic lookahead reserves. -/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

/-- Each all-period base reserve has zero projected charge. The whole
family can be restored through an arbitrary fat cap height. -/
theorem TwoAxisCondition.exists_positive_periodicCapReserves_four {P : Finset (Box 4)}
    (hP : TwoAxisCondition P) (M : ℕ+) (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)) (movie : Fin 4) :
    ∃ fat : ℕ, 0 < fat ∧ ∀ {ι : Type*} (I : Finset ι) (E : ι → HalfOpenLatticeBox 3),
      (∀ p ∈ I, ∀ j, (fat : ℤ) ≤ (E p).upper j - (E p).lower j) →
      (∀ p ∈ I, ∀ j, (M : ℤ) ∣ (E p).upper j - (E p).lower j) →
      ((I : Set ι).PairwiseDisjoint fun p => (E p).finsetCells) →
      let reserve := I.biUnion fun p => (E p).finsetCells
      ∀ (V : Finset (Site 3)) (start : ℤ) (height : ℕ), fat ≤ height → reserve ⊆ V →
      finiteRegionCharge (ContinuousRectangleTilings.deleteAxisPalette P movie) V = 0 →
      finiteRegionCharge (ContinuousRectangleTilings.deleteAxisPalette P movie) (V \ reserve) = 0 ∧
        FiniteRegionTiling P (extrudedRegion movie start height reserve) := by
  obtain ⟨C, fill⟩ := exists_twoPeriodicBoxTiling_threshold_four hP M hM
  let fat := max 1 C
  have hC : C ≤ fat := le_max_right _ _
  refine ⟨fat, lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _), ?_⟩
  intro ι I E hWidth hPeriod hSep reserve V start height hHeight hSub hZero
  let Q := ContinuousRectangleTilings.deleteAxisPalette P movie
  have hQ : ∀ R ∈ Q, ∀ j, (R j : ℕ) ∣ (M : ℕ) := by
    intro R hR j
    obtain ⟨T, hT, rfl⟩ := Finset.mem_image.mp hR
    exact hM T hT (movie.succAbove j)
  have hz : finiteRegionCharge Q reserve = 0 := by
    change finiteRegionCharge Q (I.biUnion fun p => (E p).finsetCells) = 0
    unfold finiteRegionCharge
    rw [Finset.sum_biUnion hSep]
    apply Finset.sum_eq_zero
    intro p hp
    exact (hP.deleteAxisPalette movie).finiteRegionCharge_periodicSide_three M hQ (E p)
      (fun j => sub_nonneg.mp ((Int.natCast_nonneg fat).trans (hWidth p hp j))) 0 (hPeriod p hp 0)
  constructor
  · change finiteRegionCharge Q (V \ reserve) = 0
    rw [finiteRegionCharge_sdiff_of_subset _ _ _ hSub, hZero, hz, sub_self]
  · change FiniteRegionTiling P (extrudedRegion movie start height (I.biUnion fun p => (E p).finsetCells))
    rw [extrudedRegion_biUnion]
    apply FiniteRegionTiling.biUnion
    · intro p hp q hq hn
      exact extrudedRegion_disjoint _ _ _ (hSep hp hq hn)
    · intro p hp
      rw [extrudedRegion_box]
      apply fill
      · intro j
        obtain he | ⟨j, rfl⟩ := Fin.eq_self_or_eq_succAbove movie j
        · subst j
          simpa only [extrudedBox_normal_lower, extrudedBox_normal_upper, add_sub_cancel_left] using
            Int.ofNat_le.mpr (hC.trans hHeight)
        · rw [extrudedBox_transverse_lower, extrudedBox_transverse_upper]
          exact (Int.ofNat_le.mpr hC).trans (hWidth p hp j)
      · refine ⟨movie.succAbove 0, movie.succAbove 1, fun h => (by decide : (0 : Fin 3) ≠ 1)
          ((Fin.succAbove_right_injective (p := movie)) h), ?_, ?_⟩
        · simpa only [extrudedBox_transverse_lower, extrudedBox_transverse_upper] using hPeriod p hp 0
        · simpa only [extrudedBox_transverse_lower, extrudedBox_transverse_upper] using hPeriod p hp 1

end ContinuousRectangleTilings

namespace ContinuousRectangleTilings.ProjectedArray

variable {P : Finset (Box 4)} {movie : Fin 4} {scale : ℕ}

/-- The top cap closes its temporary reserves by actual positive
tilings. Its arrays and inward ports stay at their original anchors. -/
theorem finalStage_of_compiledCap_with_lookahead {ι : Type*}
    (I : Finset ι) (a : ι → Atom P)
    (start : ℤ) (height : ℕ) (base physical temporary : Finset (Site 3)) (ports : Finset (Site 4))
    (hScale : 0 < scale) (hHeight : 0 < height) (hPhysical : physical ∪ temporary ⊆ base)
    (hClear : Disjoint physical temporary)
    (hType : ∀ p ∈ I, (a p).height = height)
    (hPair : (I : Set ι).PairwiseDisjoint (fun p => (arrayFootprint movie (a p) scale).finsetCells))
    (hDisjoint : Disjoint (arrayInputPrefix I movie scale start a) ports)
    (hSub : arrayInputPrefix I movie scale start a ∪ ports ⊆
      extrudedRegion movie start height (base \ (physical ∪ temporary)))
    (hFill : FiniteRegionTiling P (extrudedRegion movie start height (base \ (physical ∪ temporary)) \
      (arrayInputPrefix I movie scale start a ∪ ports)))
    (hTemporary : FiniteRegionTiling P (extrudedRegion movie start height temporary)) :
    ∃ A : ArrayBoundary P movie scale,
      A.carriers.card = I.card ∧ (∀ p ∈ A.carriers, A.height p = height) ∧
      A.below start = arrayInputPrefix I movie scale start a ∧
      PositiveArrayStage base A (ArrayBoundary.empty P movie scale)
        (extrudedRegion movie start height physical ∪ ports) start height := by
  obtain ⟨A, hCard, hHt, hRead, hStage⟩ := finalStage_of_compiledCap I a start height base (physical ∪ temporary)
    ports hScale hHeight hPhysical hType hPair hDisjoint hSub hFill
  let P₀ := extrudedRegion movie start height physical
  let temp := extrudedRegion movie start height temporary
  have hSplit : extrudedRegion movie start height (physical ∪ temporary) = P₀ ∪ temp := by
    ext u
    simp only [mem_extrudedRegion, Finset.mem_union, P₀, temp]
    tauto
  have hd : Disjoint ports temp := by
    have ht : Disjoint (base \ (physical ∪ temporary)) temporary := Finset.sdiff_disjoint.mono_right Finset.subset_union_right
    exact (extrudedRegion_disjoint movie start height ht).mono_left (Finset.subset_union_right.trans hSub)
  have hUnion : extrudedRegion movie start height (physical ∪ temporary) ∪ ports = (P₀ ∪ ports) ∪ temp := by
    rw [hSplit, Finset.union_right_comm]
  rw [hUnion] at hStage
  exact ⟨A, hCard, hHt, hRead, hStage.restoreReserve
    (Finset.disjoint_union_left.mpr ⟨extrudedRegion_disjoint movie start height hClear, hd⟩) hTemporary⟩

end ContinuousRectangleTilings.ProjectedArray
