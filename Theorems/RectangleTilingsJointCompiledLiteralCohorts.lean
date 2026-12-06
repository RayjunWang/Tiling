import Theorems.RectangleTilingsLiteralCohortArrayStage
import Theorems.RectangleTilingsProtectedNeutralArrayBirth

/-! Joint protected export selection from all actual heterogeneous event cohorts. -/
set_option autoImplicit false
set_option maxHeartbeats 3900000
noncomputable section

namespace ContinuousRectangleTilings

open ProjectedArray

/-- Select all literal top ports in a single protected compiler. Its
lower transverse width is fixed before the cohort count, and ports
from distinct literal cuts have the same projected separation as
ports within a cohort. -/
theorem TwoAxisCondition.exists_jointCompiledLiteralCohorts_four {P : Finset (Box 4)}
    (hP : TwoAxisCondition P) (M : ℕ+) (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ))
    (movie : Fin 4) (floor : ℕ) (G : ℤ) (hG : 0 ≤ G) :
    ∃ lower upper exportWidth : ℕ, 0 < lower ∧ 0 < upper ∧ 0 < exportWidth ∧ floor ≤ exportWidth ∧
    ∀ {κ : Type} [Fintype κ] (start : ℤ) (height scale bound : ℕ)
      (cut : κ → ℤ) (input core : κ → Finset (Site 3))
      (count : κ → ℕ) (a : ∀ c, Fin (count c) → Atom P),
      let arena (c : κ) := input c ∪ core c
      let arrays (c : κ) := arrayRowBase movie scale (a c)
      (∀ c, start + (lower : ℤ) ≤ cut c ∧ cut c + (upper : ℤ) ≤ start + (height : ℤ)) →
      (Pairwise fun c d => Disjoint (arena c) (arena d)) → (∀ c, Disjoint (input c) (core c)) →
      (∀ c, arrays c ⊆ arena c) → (∀ c j, (a c j).height = (cut c - start).toNat) →
      (∀ c, Pairwise fun j k => Disjoint (arrayFootprint movie (a c j) scale).finsetCells
        (arrayFootprint movie (a c k) scale).finsetCells) →
      (∀ c, CohortCoreCover M lower (core c)) →
      (∀ c, AuxiliaryBasePrimitiveCover M upper bound (arena c \ arrays c)) →
      ∃ X : ∀ c, CompiledLiteralCohort P M movie scale upper bound start (cut c) height (arena c) (input c) (a c),
        (∀ c t j, j ≠ (X c).exports.normal t →
          (exportWidth : ℤ) ≤ ((X c).exports.box t).upper j - ((X c).exports.box t).lower j) ∧
        Pairwise (fun p q : Σ c, Fin (X c).exports.cover.count =>
          (projectedLatticeBox ((X p.1).exports.box p.2) movie).SeparatedBy
            (projectedLatticeBox ((X q.1).exports.box q.2) movie) G) := by
  obtain ⟨lower, hL, fillLower⟩ := CohortCoreCover.exists_originalPrefix_threshold hP
  obtain ⟨exportWidth, upper, hE, hFloor, hU, fillUpper⟩ :=
    exists_jointProtectedRowExports_four_withFloor hP M hM movie floor G hG
  refine ⟨lower, upper, exportWidth, hL, hU, hE, hFloor, ?_⟩
  intro κ _ start height scale bound cut input core count a arena arrays hCut hApart hInput hArrays hHeights
    hArrayDisj lowerCover upperCover
  let top := start + (height : ℤ)
  let front (c : κ) := (cut c - start).toNat
  let rear (c : κ) := (top - cut c).toNat
  have hFits (c : κ) : start ≤ cut c ∧ cut c ≤ top := by
    have h := hCut c
    have hl := Int.natCast_nonneg lower
    have hu := Int.natCast_nonneg upper
    dsimp only [top]
    omega
  have hFront (c : κ) : (front c : ℤ) = cut c - start := Int.toNat_of_nonneg (sub_nonneg.mpr (hFits c).1)
  have hRear (c : κ) : (rear c : ℤ) = top - cut c := Int.toNat_of_nonneg (sub_nonneg.mpr (hFits c).2)
  have hStart (c : κ) : start + (front c : ℤ) = cut c := by rw [hFront]; omega
  have hTop (c : κ) : cut c + (rear c : ℤ) = top := by rw [hRear]; omega
  have hTime (c : κ) : front c + rear c = height := by
    apply Int.ofNat_inj.mp
    rw [Nat.cast_add, hFront, hRear]
    dsimp only [top]
    omega
  have hMinFront (c : κ) : lower ≤ front c := by
    apply Int.ofNat_le.mp
    rw [hFront]
    have h := (hCut c).1
    omega
  have hMinRear (c : κ) : upper ≤ rear c := by
    apply Int.ofNat_le.mp
    rw [hRear]
    have h := (hCut c).2
    dsimp only [top]
    omega
  obtain ⟨R, hWidth, hSeparate, hFill, _⟩ := fillUpper bound (fun c => arena c \ arrays c) upperCover
    cut rear (fun _ _ he => (hApart he).mono Finset.sdiff_subset Finset.sdiff_subset) hMinRear
  let X (c : κ) : CompiledLiteralCohort P M movie scale upper bound start (cut c) height (arena c) (input c) (a c) := by
    let outlet := (R c).castTop top (hTop c)
    have hl : FiniteRegionTiling P (extrudedRegion movie start (front c) (arena c \ input c)) := by
      change FiniteRegionTiling P (extrudedRegion movie start (front c) ((input c ∪ core c) \ input c))
      rw [Finset.union_sdiff_cancel_left (hInput c)]
      exact fillLower M hM (core c) (lowerCover c) movie start (front c) (hMinFront c)
    have hEmpty : extrudedRegion movie start (front c + rear c) (arena c \ arena c) = ∅ := by
      ext u
      simp [mem_extrudedRegion]
    have he : FiniteRegionTiling P (extrudedRegion movie start (front c + rear c) (arena c \ arena c)) := by
      rw [hEmpty]
      exact FiniteRegionTiling.empty P
    have hs := (R c).contained
    have hu := hFill c
    simp only [literalTailRegion, add_sub_cancel_left, Int.toNat_natCast] at hs hu
    have hc := networkPrefix_assemble_with_exports movie start (front c) (rear c) (arena c) (arena c)
      (input c) (arrays c) (R c).region Finset.Subset.rfl Finset.subset_union_left (hArrays c)
      (by rw [hStart]; exact hs) he hl (by rw [hStart]; exact hu)
    refine ⟨hFits c, Finset.subset_union_left, hArrays c, hHeights c, hArrayDisj c, outlet, ?_⟩
    rw [hTime, hStart] at hc
    exact hc
  refine ⟨X, ?_, ?_⟩
  · intro c t j hj
    exact (hWidth c t j hj).1
  · exact hSeparate

end ContinuousRectangleTilings
