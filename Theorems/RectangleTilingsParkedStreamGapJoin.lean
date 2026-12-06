import Theorems.RectangleTilingsStreamJoins
import Theorems.RectangleTilingsLiteralMoviePortPhaseData

/-! Positive joins from each parked source through an arbitrary periodic gap. -/

set_option autoImplicit false
set_option maxHeartbeats 2250000
noncomputable section

namespace ContinuousRectangleTilings

/-- The empty space between two array or collector stages can be
arbitrarily long. Every phase-matched stream keeps its literal normal
support and its parked base footprint throughout the join. -/
theorem TwoAxisCondition.exists_parkedStreamGapJoin_four {P : Finset (Box 4)}
    (hP : TwoAxisCondition P) (movie : Fin 4) :
    ∃ minimum : ℕ, 0 < minimum ∧
    ∀ (M : ℕ) (hM : ∀ R ∈ P, ∀ k, (R k : ℕ) ∣ M)
      {ι : Type} (I : Finset ι) (normal : ι → Fin 4) (F : ι → HalfOpenLatticeBox 3),
    (∀ p ∈ I, normal p ≠ movie) →
    (∀ p ∈ I, ∀ j, (F p).lower j ≤ (F p).upper j) →
    (∀ p ∈ I, ∀ j, movie.succAbove j ≠ normal p → (minimum : ℤ) ≤ (F p).upper j - (F p).lower j) →
    (∀ p ∈ I, ∀ j, movie.succAbove j = normal p → (M : ℤ) ∣ (F p).upper j - (F p).lower j) →
    ((I : Set ι).PairwiseDisjoint fun p => (F p).finsetCells) →
    ∀ (start : ℤ) (height through : ℕ) (before after : ι → ℕ),
      M ∣ height → M ∣ through →
      (∀ p ∈ I, before p ≤ height ∧ Nat.ModEq M (before p) (after p)) →
      let body (p : ι) :=
        (extrudedRegion movie (start + (before p : ℤ)) (height - before p) (F p).finsetCells ∪
          extrudedRegion movie (start + (height : ℤ)) through (F p).finsetCells) ∪
          extrudedRegion movie (start + ((height + through : ℕ) : ℤ)) (after p) (F p).finsetCells
      FiniteRegionTiling P (I.biUnion body) := by
  classical
  have localJoin (i : {i : Fin 4 // i ≠ movie}) :=
    hP.exists_originalStreamJoin_four movie i.val i.property
  let cutoff (i : {i : Fin 4 // i ≠ movie}) := (localJoin i).choose
  let minimum := (Finset.univ.sup cutoff) + 1
  refine ⟨minimum, Nat.succ_pos _, ?_⟩
  intro M hM ι I normal F hNe hOrder hMin hPeriod hDis start height through before after hHeight hThrough hCompat body
  apply FiniteRegionTiling.biUnion
  · intro p hp q hq hne
    apply Finset.disjoint_left.mpr
    intro u hu hv
    have projection (p : ι) (h : u ∈ body p) : movie.removeNth u ∈ (F p).finsetCells := by
      rcases Finset.mem_union.mp h with h | h
      · rcases Finset.mem_union.mp h with h | h
        · exact ((mem_extrudedRegion _ _ _ _ _).mp h).2.2
        · exact ((mem_extrudedRegion _ _ _ _ _).mp h).2.2
      · exact ((mem_extrudedRegion _ _ _ _ _).mp h).2.2
    exact Finset.disjoint_left.mp (hDis hp hq hne) (projection p hu) (projection q hv)
  · intro p hp
    let i : {i : Fin 4 // i ≠ movie} := ⟨normal p, hNe p hp⟩
    have hSmall : (cutoff i : ℤ) ≤ minimum :=
      Int.ofNat_le.mpr ((Finset.le_sup (f := cutoff) (Finset.mem_univ i)).trans (Nat.le_succ _))
    have result := ((localJoin i).choose_spec).2 M hM (F p) (hOrder p hp)
      (fun j hj => hSmall.trans (hMin p hp j hj)) (hPeriod p hp)
      start (height + through) (before p) (after p)
      ((hCompat p hp).1.trans (Nat.le_add_right _ _)) (dvd_add hHeight hThrough) (hCompat p hp).2
    have hMiddle : start + (before p : ℤ) + ((height - before p : ℕ) : ℤ) =
        start + (height : ℤ) := by
      rw [Nat.cast_sub (hCompat p hp).1]
      ring
    have hPart := (extrudedRegion_append movie (F p).finsetCells (start + (before p : ℤ))
      (height - before p) through).2
    rw [hMiddle, show height - before p + through = height + through - before p by
      have h := (hCompat p hp).1; omega] at hPart
    change FiniteRegionTiling P
      ((extrudedRegion movie _ _ (F p).finsetCells ∪ extrudedRegion movie _ _ (F p).finsetCells) ∪
        extrudedRegion movie _ _ (F p).finsetCells)
    rw [hPart]
    exact result.2

end ContinuousRectangleTilings

