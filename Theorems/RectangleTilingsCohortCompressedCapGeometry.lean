import Theorems.RectangleTilingsCohortStretchCover

/-! A bounded compressed chart including every actual rectangular hole cut. -/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

open scoped BigOperators

section

variable {V ι : Type} [Fintype V] (B : V → HalfOpenLatticeBox 3)
  (old : V → Finset ι) (H : V → ι → HalfOpenLatticeBox 3)

def cohortPuncturedCells : Finset (Site 3) :=
  Finset.univ.biUnion fun v => (B v).finsetCells \ (old v).biUnion (fun p => (H v p).finsetCells)

def cohortChartCuts (j : Fin 3) : Finset ℤ :=
  Finset.univ.biUnion fun v => { (B v).lower j, (B v).upper j } ∪
    (old v).biUnion fun p => { (H v p).lower j, (H v p).upper j }

theorem cohortChartCuts_box (v : V) : UsesCuts (cohortChartCuts B old H) (B v) := by
  intro j
  constructor <;> apply Finset.mem_biUnion.mpr <;>
    exact ⟨v, Finset.mem_univ _, Finset.mem_union_left _ (by simp)⟩

theorem cohortChartCuts_hole (v : V) {p : ι} (hp : p ∈ old v) : UsesCuts (cohortChartCuts B old H) (H v p) := by
  intro j
  constructor <;> apply Finset.mem_biUnion.mpr <;>
    exact ⟨v, Finset.mem_univ _, Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨p, hp, by simp⟩)⟩

theorem cohortChartCuts_card_le {N oldCount : ℕ} (hN : Fintype.card V ≤ N)
    (hOld : ∀ t, (old t).card ≤ oldCount) (j : Fin 3) :
    (cohortChartCuts B old H j).card ≤ N * (2 + oldCount * 2) := by
  classical
  have hTwo (x y : ℤ) : ({x, y} : Finset ℤ).card ≤ 2 := Finset.card_insert_le _ _
  unfold cohortChartCuts
  apply Finset.card_biUnion_le.trans
  calc
    _ ≤ ∑ _t : V, (2 + oldCount * 2) := by
      apply Finset.sum_le_sum
      intro t _
      apply (Finset.card_union_le _ _).trans
      apply Nat.add_le_add (hTwo _ _)
      calc
        _ ≤ ∑ p ∈ old t, ({(H t p).lower j, (H t p).upper j} : Finset ℤ).card := Finset.card_biUnion_le
        _ ≤ ∑ _p ∈ old t, 2 := Finset.sum_le_sum (fun p _ => hTwo _ _)
        _ = (old t).card * 2 := by simp
        _ ≤ oldCount * 2 := Nat.mul_le_mul_right _ (hOld t)
    _ = Fintype.card V * (2 + oldCount * 2) := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ hN

variable {M : ℕ+} {keep : ℕ} (C : ∀ i, FiniteCutCompression (cohortChartCuts B old H i) M keep)

theorem stretch_compressed_puncturedCells :
    stretchRegion (fun j => (C j).stretch)
      (cohortPuncturedCells (fun v => compressCutBox C (B v)) old (fun v p => compressCutBox C (H v p))) =
        cohortPuncturedCells B old H := by
  let φ := fun j => (C j).stretch
  have hm (j : Fin 3) : StrictMono (φ j) := (C j).mono
  unfold cohortPuncturedCells
  rw [stretchRegion_biUnion]
  apply Finset.biUnion_congr rfl
  intro v _
  rw [stretchRegion_sdiff φ hm, stretchRegion_box φ hm,
    stretched_compressCutBox C (B v) (cohortChartCuts_box B old H v),
    stretchRegion_biUnion]
  congr 1
  apply Finset.biUnion_congr rfl
  intro p hp
  rw [stretchRegion_box φ hm, stretched_compressCutBox C (H v p) (cohortChartCuts_hole B old H v hp)]

/-- A cube containing the compressed chart, depending only on its counts
and the fixed gap and period parameters. -/
def compressedCohortBoundingCube (M : ℕ+) (keep N oldCount : ℕ) : HalfOpenLatticeBox 3 :=
  ⟨0, fun _ => (M : ℤ) + (N * (2 + oldCount * 2) : ℕ) * (keep + (M : ℤ))⟩

theorem compressed_puncturedCells_subset_cube {N oldCount : ℕ} (hN : Fintype.card V ≤ N)
    (hOld : ∀ t, (old t).card ≤ oldCount) :
    cohortPuncturedCells (fun v => compressCutBox C (B v)) old (fun v p => compressCutBox C (H v p)) ⊆
      (compressedCohortBoundingCube M keep N oldCount).finsetCells := by
  intro u hu
  obtain ⟨v, _, hu⟩ := Finset.mem_biUnion.mp hu
  have hp := (Finset.mem_sdiff.mp hu).1
  apply ((compressedCohortBoundingCube M keep N oldCount).mem_finsetCells_iff u).mpr
  intro j
  have hL := (C j).bounded _ (cohortChartCuts_box B old H v j).1
  have hU := (C j).bounded _ (cohortChartCuts_box B old H v j).2
  have hN' : ((cohortChartCuts B old H j).card : ℤ) ≤ (N * (2 + oldCount * 2) : ℕ) := by
    exact_mod_cast cohortChartCuts_card_le B old H hN hOld j
  have hUB : (C j).compressed ((B v).upper j) ≤ (compressedCohortBoundingCube M keep N oldCount).upper j := by
    refine hU.2.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right hN' ?_))
    positivity
  have h := ((compressCutBox C (B v)).mem_finsetCells_iff u).mp hp j
  exact ⟨hL.1.trans h.1, h.2.trans_le hUB⟩

end

theorem AnchoredBox.anchor_mem_finsetCells {Q : Finset (Box 3)} (R : AnchoredBox Q) :
    R.anchor ∈ R.finsetCells := by
  rw [R.mem_finsetCells_iff, R.mem_cells_iff_bounds]
  intro i
  refine ⟨le_rfl, ?_⟩
  have h : 0 < (R.tile.val i : ℤ) := by exact_mod_cast (R.tile.val i).pos
  omega

theorem finiteTileCount_le_regionCard {Q : Finset (Box 3)} (tiles : Finset (AnchoredBox Q))
    (hDisj : (tiles : Set (AnchoredBox Q)).PairwiseDisjoint AnchoredBox.finsetCells)
    {U : Finset (Site 3)} (hU : tiles.biUnion AnchoredBox.finsetCells ⊆ U) :
    tiles.card ≤ U.card := by
  classical
  apply Finset.card_le_card_of_injOn AnchoredBox.anchor
  · intro t ht
    exact hU (Finset.mem_biUnion.mpr ⟨t, ht, t.anchor_mem_finsetCells⟩)
  · intro t ht s hs he
    by_contra hne
    exact Finset.disjoint_left.mp (hDisj ht hs hne) t.anchor_mem_finsetCells
      (he.symm ▸ s.anchor_mem_finsetCells)

end ContinuousRectangleTilings

