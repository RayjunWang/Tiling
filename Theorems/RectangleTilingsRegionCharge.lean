import Theorems.RectangleTilingsCharges
import Theorems.RectangleTilingsGeometry
import Mathlib.Algebra.BigOperators.Ring.Finset

set_option autoImplicit false

namespace ContinuousRectangleTilings

open scoped BigOperators

noncomputable section

/-- The Laurent monomial for the lattice point u. -/
def latticeMonomial {d : ℕ} (u : Site d) : LaurentRing d :=
  AddMonoidAlgebra.of ℤ (Site d) (Multiplicative.ofAdd u)

@[simp] theorem latticeMonomial_add {d : ℕ} (u v : Site d) :
    latticeMonomial (u + v) = latticeMonomial u * latticeMonomial v :=
  (AddMonoidAlgebra.of ℤ (Site d)).map_mul (Multiplicative.ofAdd u) (Multiplicative.ofAdd v)

private theorem offsetVector_eq_sum {d : ℕ} {R : Box d} (o : Offset R) :
    offsetVector o = ∑ i : Fin d, Pi.single i ((o i).val : ℤ) := by
  funext j
  simp [offsetVector, Finset.sum_apply, Pi.single_apply]

private theorem coordinateMonomial_pow {d : ℕ} (i : Fin d) (n : ℕ) :
    (coordinateMonomial i : LaurentRing d) ^ n = latticeMonomial (Pi.single i (n : ℤ)) := by
  change latticeMonomial (Pi.single i (1 : ℤ)) ^ n = _
  unfold latticeMonomial
  rw [← map_pow, ← ofAdd_nsmul]
  have h : n • (Pi.single i (1 : ℤ) : Site d) = Pi.single i (n : ℤ) := by
    funext j
    by_cases hj : j = i <;> simp [Pi.single_apply, hj]
  rw [h]

theorem rectangleLaurentPolynomial_eq_sum_offsets {d : ℕ} (R : Box d) :
    rectangleLaurentPolynomial (fun i => (R i : ℕ)) =
      ∑ o : Offset R, latticeMonomial (offsetVector o) := by
  unfold rectangleLaurentPolynomial geometricFactor
  simp_rw [← Fin.sum_univ_eq_sum_range]
  rw [Fintype.prod_sum]
  refine Finset.sum_congr rfl fun o _ => ?_
  simp_rw [coordinateMonomial_pow]
  rw [offsetVector_eq_sum]
  unfold latticeMonomial
  rw [ofAdd_sum, map_prod]

/-- The finite set of cells in a single translated box. -/
def AnchoredBox.finsetCells {d : ℕ} {P : Finset (Box d)} (T : AnchoredBox P) :
    Finset (Site d) :=
  Finset.univ.map {
    toFun := fun o : Offset T.tile.val => T.anchor + offsetVector o
    inj' := by
      intro a b hab
      have h := add_left_cancel hab
      funext i
      apply Fin.ext
      exact Int.ofNat_inj.mp (congrFun h i) }

theorem AnchoredBox.mem_finsetCells_iff {d : ℕ} {P : Finset (Box d)}
    (T : AnchoredBox P) (u : Site d) : u ∈ T.finsetCells ↔ u ∈ T.cells := by
  simp [AnchoredBox.finsetCells, AnchoredBox.cells]

/-- The charge of a finite lattice region is the sum of its monomials in the tile quotient. -/
def finiteRegionCharge {d : ℕ} (P : Finset (Box d)) (region : Finset (Site d)) :
    RectangleChargeRing P :=
  ∑ u ∈ region, Ideal.Quotient.mk (rectangleChargeIdeal P) (latticeMonomial u)

theorem finiteRegionCharge_union {d : ℕ} (P : Finset (Box d))
    (A B : Finset (Site d)) (h : Disjoint A B) :
    finiteRegionCharge P (A ∪ B) = finiteRegionCharge P A + finiteRegionCharge P B :=
  Finset.sum_union h

/-- Every translate of a palette tile has zero charge. -/
theorem AnchoredBox.finiteRegionCharge_eq_zero {d : ℕ} {P : Finset (Box d)}
    (T : AnchoredBox P) : finiteRegionCharge P T.finsetCells = 0 := by
  unfold finiteRegionCharge AnchoredBox.finsetCells
  simp only [Finset.sum_map, Function.Embedding.coeFn_mk, latticeMonomial_add, map_mul]
  rw [← Finset.mul_sum, ← map_sum, ← rectangleLaurentPolynomial_eq_sum_offsets]
  change _ * rectangleCharge P (fun i => (T.tile.val i : ℕ)) = 0
  rw [rectangleCharge_eq_zero_of_mem T.tile.property, mul_zero]

/-- Every finite disjoint union of translated palette tiles has zero charge. -/
theorem finiteRegionCharge_tile_union {d : ℕ} {P : Finset (Box d)}
    (T : Finset (AnchoredBox P))
    (hT : (T : Set (AnchoredBox P)).PairwiseDisjoint AnchoredBox.finsetCells) :
    finiteRegionCharge P (T.biUnion AnchoredBox.finsetCells) = 0 := by
  unfold finiteRegionCharge
  rw [Finset.sum_biUnion hT]
  exact Finset.sum_eq_zero fun B _ => B.finiteRegionCharge_eq_zero

def tilesMeetingRegion {d : ℕ} {P : Finset (Box d)} (x : Site d → TileLabel P)
    (region : Finset (Site d)) : Finset (AnchoredBox P) := by
  classical
  exact region.image (tileAt x)

/-- The charge of a finite region is the sum of charges of its intersections
    with the tiles that cross its boundary. Contained tiles contribute zero. -/
theorem finiteRegionCharge_eq_sum_crossing_tiles {d : ℕ} {P : Finset (Box d)}
    {x : Site d → TileLabel P} (hx : IsTiling x) (region : Finset (Site d)) :
    finiteRegionCharge P region =
      ∑ T ∈ (tilesMeetingRegion x region).filter (fun T => ¬ T.finsetCells ⊆ region),
        finiteRegionCharge P (region ∩ T.finsetCells) := by
  classical
  let tiles := tilesMeetingRegion x region
  let part (T : AnchoredBox P) := region ∩ T.finsetCells
  have ht (T : AnchoredBox P) (hT : T ∈ tiles) : T ∈ anchoredBoxes x := by
    obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hT
    exact tileAt_mem_anchoredBoxes x u
  have hdisj : (tiles : Set (AnchoredBox P)).PairwiseDisjoint part := by
    intro T hT U hU hTU
    apply Finset.disjoint_left.mpr
    intro u huT huU
    have hT' := (T.mem_finsetCells_iff u).mp (Finset.mem_inter.mp huT).2
    have hU' := (U.mem_finsetCells_iff u).mp (Finset.mem_inter.mp huU).2
    exact Set.disjoint_left.mp (hx.pairwiseDisjoint_cells (ht T hT) (ht U hU) hTU) hT' hU'
  have hcover : tiles.biUnion part = region := by
    ext u
    constructor
    · intro hu
      obtain ⟨T, _, h⟩ := Finset.mem_biUnion.mp hu
      exact (Finset.mem_inter.mp h).1
    · intro hu
      exact Finset.mem_biUnion.mpr ⟨tileAt x u, Finset.mem_image.mpr ⟨u, hu, rfl⟩,
        Finset.mem_inter.mpr ⟨hu, ((tileAt x u).mem_finsetCells_iff u).mpr
          (mem_cells_tileAt x u)⟩⟩
  have hsum : finiteRegionCharge P region = ∑ T ∈ tiles, finiteRegionCharge P (part T) := by
    rw [← hcover]
    unfold finiteRegionCharge
    exact Finset.sum_biUnion hdisj
  change finiteRegionCharge P region =
    ∑ T ∈ tiles.filter (fun T => ¬ T.finsetCells ⊆ region), finiteRegionCharge P (part T)
  rw [hsum]
  apply (Finset.sum_filter_of_ne ?_).symm
  intro T _ hne hcontained
  apply hne
  have he : part T = T.finsetCells := Finset.inter_eq_right.mpr hcontained
  rw [he]
  exact T.finiteRegionCharge_eq_zero

end

end ContinuousRectangleTilings
