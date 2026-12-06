import Theorems.RectangleTilingsArrayHeightGroups
import Theorems.RectangleTilingsArraySaturation
import Theorems.RectangleTilingsArrayGeometry

/-!
# Polynomial charges of actual fat array prisms

The transverse footprint keeps its literal physical size. Its period-base
charge and every actual normal endpoint are mapped to the array polynomial.
-/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings.ProjectedArray

open scoped BigOperators

variable {P : Finset (Box 4)}

theorem regionChargeToArrayLaurent_extruded (P : Finset (Box 4)) (M : ℕ+) (i : Fin 4)
    (start : ℤ) (L : ℕ) (F : Finset (Site 3)) :
    regionChargeToArrayLaurent P M i (finiteRegionCharge P (extrudedRegion i start L F)) =
      Ideal.Quotient.mk (laurentRelationIdeal P M i)
        (LaurentPolynomial.C (finiteRegionCharge (periodPalette M) F) *
          LaurentPolynomial.T start * geometricFactor (LaurentPolynomial.T 1) L) := by
  rw [regionChargeToArrayLaurent_finiteRegion, extrudedRegion,
    Finset.sum_image (fun p _ q _ h => extrusionPoint_injective i start h), Finset.sum_product]
  congr 1
  simp only [extrusionPoint, Fin.removeNth_insertNth, Fin.insertNth_apply_same]
  simp_rw [LaurentPolynomial.T_add, ← Finset.sum_mul, ← mul_assoc]
  rw [← Finset.mul_sum]
  have hheight : (∑ k : Fin L, (LaurentPolynomial.T (k.val : ℤ) : LaurentPolynomial (Base M))) =
      geometricFactor (LaurentPolynomial.T 1) L := by
    rw [Fin.sum_univ_eq_sum_range (fun k : ℕ => (LaurentPolynomial.T (k : ℤ) : LaurentPolynomial (Base M)))]
    simp [geometricFactor, LaurentPolynomial.T_pow]
  rw [hheight, finiteRegionCharge, map_sum]
  rfl

def fatAtomRegion (i : Fin 4) (a : Atom P) (scale : ℕ) (start : ℤ) : Finset (Site 4) :=
  extrudedRegion i start a.height (arrayFootprint i a scale).finsetCells

theorem regionChargeToArrayLaurent_fatAtom (M : ℕ+) (i : Fin 4)
    (a : Atom P) (scale : ℕ) (ha : Nat.ModEq (M : ℕ) scale 1) (start : ℤ) :
    regionChargeToArrayLaurent P M i (finiteRegionCharge P (fatAtomRegion i a scale start)) =
      Ideal.Quotient.mk (laurentRelationIdeal P M i)
        (LaurentPolynomial.T start * Polynomial.toLaurent (atomCharge M i a)) := by
  rw [fatAtomRegion, regionChargeToArrayLaurent_extruded, arrayFootprint_charge M i a scale ha]
  congr 1
  rw [atomCharge, map_mul, Polynomial.toLaurent_C, map_geometricFactor, Polynomial.toLaurent_X]
  ring

def placedArrayInventory {ι : Type*} (I : Finset ι) (atoms : ι → Atom P) : Multiset (Atom P) :=
  I.val.map atoms

theorem inventoryCharge_placedArrayInventory {ι : Type*} (M : ℕ+) (i : Fin 4) (I : Finset ι)
    (atoms : ι → Atom P) :
    inventoryCharge M i (placedArrayInventory I atoms) = ∑ j ∈ I, atomCharge M i (atoms j) := by
  change ((I.val.map atoms).map (atomCharge M i)).sum = _
  rw [Multiset.map_map]
  rfl

theorem regionChargeToArrayLaurent_placedInventory {ι : Type*} (M : ℕ+) (i : Fin 4)
    (I : Finset ι) (atoms : ι → Atom P) (scale : ℕ) (ha : Nat.ModEq (M : ℕ) scale 1) (start : ℤ)
    (hdis : (I : Set ι).PairwiseDisjoint (fun j => fatAtomRegion i (atoms j) scale start)) :
    regionChargeToArrayLaurent P M i
        (finiteRegionCharge P (I.biUnion fun j => fatAtomRegion i (atoms j) scale start)) =
      Ideal.Quotient.mk (laurentRelationIdeal P M i)
        (LaurentPolynomial.T start *
          Polynomial.toLaurent (inventoryCharge M i (placedArrayInventory I atoms))) := by
  have hsum : finiteRegionCharge P (I.biUnion fun j => fatAtomRegion i (atoms j) scale start) =
      ∑ j ∈ I, finiteRegionCharge P (fatAtomRegion i (atoms j) scale start) := by
    unfold finiteRegionCharge
    exact Finset.sum_biUnion hdis
  rw [hsum, map_sum, inventoryCharge_placedArrayInventory, map_sum, Finset.mul_sum, map_sum]
  apply Finset.sum_congr rfl
  intro j _
  exact regionChargeToArrayLaurent_fatAtom M i (atoms j) scale ha start

/-- Equality of the actual original-tile charges of two placed arrays
gives a path of single-height neutral rows and original upward updates. -/
theorem heightGrouped_path_of_fatArray_charge_eq {ι κ : Type*} (M : ℕ+) (i : Fin 4)
    (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ))
    (I : Finset ι) (a : ι → Atom P) (J : Finset κ) (b : κ → Atom P)
    (scale : ℕ) (ha : Nat.ModEq (M : ℕ) scale 1) (start : ℤ)
    (haDisj : (I : Set ι).PairwiseDisjoint (fun j => fatAtomRegion i (a j) scale start))
    (hbDisj : (J : Set κ).PairwiseDisjoint (fun j => fatAtomRegion i (b j) scale start))
    (h : finiteRegionCharge P (I.biUnion fun j => fatAtomRegion i (a j) scale start) =
      finiteRegionCharge P (J.biUnion fun j => fatAtomRegion i (b j) scale start)) :
    HeightGroupedArrayPath M i (placedArrayInventory I a) (placedArrayInventory J b) := by
  have h' := congrArg (regionChargeToArrayLaurent P M i) h
  rw [regionChargeToArrayLaurent_placedInventory M i I a scale ha start haDisj,
    regionChargeToArrayLaurent_placedInventory M i J b scale ha start hbDisj] at h'
  let Q := Ideal.Quotient.mk (laurentRelationIdeal P M i)
  have hcancel := congrArg (fun x => Q (LaurentPolynomial.T (-start)) * x) h'
  change Q (LaurentPolynomial.T (-start)) *
      Q (LaurentPolynomial.T start * Polynomial.toLaurent (inventoryCharge M i (placedArrayInventory I a))) =
    Q (LaurentPolynomial.T (-start)) *
      Q (LaurentPolynomial.T start * Polynomial.toLaurent (inventoryCharge M i (placedArrayInventory J b))) at hcancel
  simp_rw [← map_mul, ← mul_assoc, ← LaurentPolynomial.T_add, neg_add_cancel,
    LaurentPolynomial.T_zero, one_mul] at hcancel
  apply ArrayPath.to_heightGrouped
  apply (arrayPath_iff_mem_relationIdeal M i hM _ _).mpr
  exact positive_relation_of_laurent_eq M i (fun R hR => hM R hR i) _ _ hcancel

end ContinuousRectangleTilings.ProjectedArray
