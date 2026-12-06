import Theorems.RectangleTilingsAxisBands
import Theorems.RectangleTilingsLocallyFiniteCover

/-!
# Literal intervals for relocation corrections

A normal displacement of a box transfers two literal intervals at its
ends. The identity remains exact after intersection with each coarse region.
-/

set_option autoImplicit false

namespace ContinuousRectangleTilings

open scoped BigOperators

private theorem sum_axisSlab_inter_split {d : ℕ} {A : Type*} [AddCommMonoid A]
    (B : HalfOpenLatticeBox d) (i : Fin d) (region : Finset (Site d)) (charge : Site d → A)
    (a b c : ℤ) (hab : a ≤ b) (hbc : b ≤ c) :
    (∑ u ∈ (B.axisSlab i a b).finsetCells ∩ region, charge u) +
      (∑ u ∈ (B.axisSlab i b c).finsetCells ∩ region, charge u) =
      ∑ u ∈ (B.axisSlab i a c).finsetCells ∩ region, charge u := by
  classical
  have hd : Disjoint ((B.axisSlab i a b).finsetCells ∩ region)
      ((B.axisSlab i b c).finsetCells ∩ region) :=
    (B.axisSlab_finsetCells_disjoint i a b c).mono Finset.inter_subset_left Finset.inter_subset_left
  have he : ((B.axisSlab i a b).finsetCells ∩ region) ∪
      ((B.axisSlab i b c).finsetCells ∩ region) =
      ((B.axisSlab i a b).finsetCells ∪ (B.axisSlab i b c).finsetCells) ∩ region := by
    ext u
    simp only [Finset.mem_union, Finset.mem_inter]
    tauto
  rw [← Finset.sum_union hd, he, B.axisSlab_finsetCells_split i a b c hab hbc]

/-- Difference of the displaced and original incidence charges. The formula
is exact for every fragment region and keeps the two end intervals literal. -/
theorem axisSlab_fragment_relocation {d : ℕ} {A : Type*} [AddCommGroup A]
    (B : HalfOpenLatticeBox d) (i : Fin d) (region : Finset (Site d)) (charge : Site d → A)
    (a : ℤ) (length displacement : ℕ) :
    (∑ u ∈ (B.axisSlab i (a + (displacement : ℤ))
        (a + (length : ℤ) + (displacement : ℤ))).finsetCells ∩ region, charge u) -
      (∑ u ∈ (B.axisSlab i a (a + (length : ℤ))).finsetCells ∩ region, charge u) =
    (∑ u ∈ (B.axisSlab i (a + (length : ℤ))
        (a + (length : ℤ) + (displacement : ℤ))).finsetCells ∩ region, charge u) -
      (∑ u ∈ (B.axisSlab i a (a + (displacement : ℤ))).finsetCells ∩ region, charge u) := by
  let b := a + (length : ℤ)
  let c := a + (displacement : ℤ)
  let e := a + (length : ℤ) + (displacement : ℤ)
  let F (lo hi : ℤ) := ∑ u ∈ (B.axisSlab i lo hi).finsetCells ∩ region, charge u
  have hbase : F a b + F b e = F a e :=
    sum_axisSlab_inter_split B i region charge a b e (by dsimp [b]; omega)
      (by dsimp [b, e]; omega)
  have hmove : F a c + F c e = F a e :=
    sum_axisSlab_inter_split B i region charge a c e (by dsimp [c]; omega)
      (by dsimp [c, e]; omega)
  change F c e - F a b = F b e - F a c
  calc
    _ = (F a c + F c e) - (F a b + F a c) := by abel
    _ = (F a b + F b e) - (F a b + F a c) := by rw [hmove, hbase]
    _ = _ := by abel

/-- A translation along one axis changes precisely that axis interval. -/
theorem HalfOpenLatticeBox.translate_axisSlab_single {d : ℕ}
    (B : HalfOpenLatticeBox d) (i : Fin d) (a b delta : ℤ) :
    (B.axisSlab i a b).translate (Pi.single i delta) =
      B.axisSlab i (a + delta) (b + delta) := by
  apply HalfOpenLatticeBox.ext <;> funext j <;> by_cases hj : j = i
  all_goals first
    | subst j; simp [HalfOpenLatticeBox.axisSlab, HalfOpenLatticeBox.translate, add_comm]
    | simp [HalfOpenLatticeBox.axisSlab, HalfOpenLatticeBox.translate, hj]

/-- Relocation in one coordinate has a signed correction supported on two
boxes of width equal to the displacement, in each individual incidence slot. -/
theorem axisSlab_charge_relocation {d : ℕ} (P : Finset (Box d))
    (B : HalfOpenLatticeBox d) (i : Fin d) (region : Finset (Site d))
    (a : ℤ) (length displacement : ℕ) :
    finiteRegionCharge P (((B.axisSlab i a (a + (length : ℤ))).translate
      (Pi.single i (displacement : ℤ))).finsetCells ∩ region) -
      finiteRegionCharge P ((B.axisSlab i a (a + (length : ℤ))).finsetCells ∩ region) =
    finiteRegionCharge P ((B.axisSlab i (a + (length : ℤ))
      (a + (length : ℤ) + (displacement : ℤ))).finsetCells ∩ region) -
      finiteRegionCharge P ((B.axisSlab i a (a + (displacement : ℤ))).finsetCells ∩ region) := by
  rw [B.translate_axisSlab_single]
  exact axisSlab_fragment_relocation B i region
    (fun u => Ideal.Quotient.mk (rectangleChargeIdeal P) (latticeMonomial u))
    a length displacement

end ContinuousRectangleTilings

