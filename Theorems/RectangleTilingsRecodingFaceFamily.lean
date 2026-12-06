import Theorems.RectangleTilingsRecodingFaceCharge
import Theorems.RectangleTilingsTransverseStreamParking

/-! Assemble the two literal ends of a whole recoding phase. -/

set_option autoImplicit false
set_option maxHeartbeats 2250000
noncomputable section

namespace ContinuousRectangleTilings

open scoped BigOperators

/-- Every pair stays with its original normal interval. Disjoint source
lanes and disjoint receiving lanes suffice because the two families are
placed at opposite faces. They have zero total charge even when their
normal intervals have different lengths and residues. -/
theorem TwoAxisCondition.recodingFacePairFamily_four {P : Finset (Box 4)} {ι : Type*}
    (hP : TwoAxisCondition P) (M : ℕ) (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ M)
    (movie : Fin 4) (I : Finset ι) (normal : ι → Fin 4)
    (F : ι → HalfOpenLatticeBox 3) (δ : ι → Site 3) (start : ℤ) (H : ℕ)
    (before after : ι → ℕ) (hH : M ∣ H)
    (hNE : ∀ p ∈ I, normal p ≠ movie)
    (hF : ∀ p ∈ I, ∀ j, (F p).lower j ≤ (F p).upper j)
    (hNormal : ∀ p ∈ I, ∀ j, movie.succAbove j = normal p → (M : ℤ) ∣ (F p).upper j - (F p).lower j)
    (hShift : ∀ p ∈ I, ∀ j, (M : ℤ) ∣ δ p j)
    (hKeep : ∀ p ∈ I, ∀ j, movie.succAbove j = normal p → δ p j = 0)
    (hSum : ∀ p ∈ I, M ∣ before p + after p)
    (hEnds : ∀ p ∈ I, ∀ q ∈ I, before p + after q ≤ H)
    (hInput : (I : Set ι).PairwiseDisjoint fun p => (F p).finsetCells)
    (hOutput : (I : Set ι).PairwiseDisjoint fun p => ((F p).translate (δ p)).finsetCells) :
    let input (p : ι) := extrudedRegion movie start (before p) (F p).finsetCells
    let output (p : ι) := extrudedRegion movie (start + (H : ℤ) - (after p : ℤ)) (after p)
      ((F p).translate (δ p)).finsetCells
    ((I : Set ι).PairwiseDisjoint input) ∧ ((I : Set ι).PairwiseDisjoint output) ∧
      Disjoint (I.biUnion input) (I.biUnion output) ∧
      finiteRegionCharge P (I.biUnion input ∪ I.biUnion output) = 0 := by
  classical
  intro input output
  have hI : (I : Set ι).PairwiseDisjoint input := by
    intro p hp q hq hpq
    apply Finset.disjoint_left.mpr
    intro u hu hv
    exact Finset.disjoint_left.mp (hInput hp hq hpq)
      ((mem_extrudedRegion _ _ _ _ _).mp hu).2.2 ((mem_extrudedRegion _ _ _ _ _).mp hv).2.2
  have hO : (I : Set ι).PairwiseDisjoint output := by
    intro p hp q hq hpq
    apply Finset.disjoint_left.mpr
    intro u hu hv
    exact Finset.disjoint_left.mp (hOutput hp hq hpq)
      ((mem_extrudedRegion _ _ _ _ _).mp hu).2.2 ((mem_extrudedRegion _ _ _ _ _).mp hv).2.2
  have hBoth : Disjoint (I.biUnion input) (I.biUnion output) := by
    apply Finset.disjoint_left.mpr
    intro u hu hv
    obtain ⟨p, hp, hUp⟩ := Finset.mem_biUnion.mp hu
    obtain ⟨q, hq, hLo⟩ := Finset.mem_biUnion.mp hv
    have hLt : u movie < start + (before p : ℤ) := ((mem_extrudedRegion _ _ _ _ _).mp hUp).2.1
    have hGe : start + (H : ℤ) - (after q : ℤ) ≤ u movie := ((mem_extrudedRegion _ _ _ _ _).mp hLo).1
    have hFit : ((before p + after q : ℕ) : ℤ) ≤ (H : ℤ) := Int.ofNat_le.mpr (hEnds p hp q hq)
    push_cast at hFit
    omega
  have hSumCharges (V : ι → Finset (Site 4)) (hV : (I : Set ι).PairwiseDisjoint V) :
      finiteRegionCharge P (I.biUnion V) = ∑ p ∈ I, finiteRegionCharge P (V p) := by
    unfold finiteRegionCharge
    exact Finset.sum_biUnion hV
  refine ⟨hI, hO, hBoth, ?_⟩
  rw [finiteRegionCharge_union _ _ _ hBoth, hSumCharges input hI, hSumCharges output hO, ← Finset.sum_add_distrib]
  apply Finset.sum_eq_zero
  intro p hp
  exact hP.recodingFacePair_charge_zero_four M hM movie (normal p) (hNE p hp)
    (F p) (hF p hp) (hNormal p hp) (δ p) (hShift p hp) (hKeep p hp)
    start H (before p) (after p) hH (hSum p hp)

/-- Choose both recoding widths for every source with one uniform bound
on the two new widths. -/
theorem exists_two_stream_complements_family {ι : Type*} (M : ℕ+) (before : ι → ℕ) (minimum : ℕ) :
    ∃ middle after : ι → ℕ, ∀ p, minimum ≤ middle p ∧ middle p < minimum + (M : ℕ) ∧
      minimum ≤ after p ∧ after p < minimum + (M : ℕ) ∧ (M : ℕ) ∣ before p + middle p ∧
      (M : ℕ) ∣ middle p + after p ∧ Nat.ModEq (M : ℕ) (before p) (after p) := by
  choose middle after h using fun p : ι => exists_two_stream_complements M (before p) minimum
  exact ⟨middle, after, h⟩

end ContinuousRectangleTilings
