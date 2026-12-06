import Theorems.RectangleTilingsProjectedPositiveLift
import Theorems.RectangleTilingsSubdivision
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.Group.Subgroup.Lattice

/-!
# Positive projected-tile arrays over the period base

The coefficient ring kills only the three period rods. Array atoms retain
their original tile type, integer transverse anchor, and literal natural
height. A translated row gives an entirely positive inverse, and an original
normal-side height increment gives its exact polynomial ideal relation.
-/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings.ProjectedArray

open scoped BigOperators

def periodPalette (M : ℕ+) : Finset (Box 3) := Finset.univ.image (fun j : Fin 3 => axisBar j M)

abbrev Base (M : ℕ+) := RectangleChargeRing (periodPalette M)

abbrev projectedTileCharge {P : Finset (Box 4)} (M : ℕ+) (i : Fin 4) (R : ↥P) : Base M :=
  rectangleCharge (periodPalette M) (fun j => (deleteAxisBox i R.val j : ℕ))

/-- The projected original-tile ideal inside the period base. -/
def footprintIdeal (P : Finset (Box 4)) (M : ℕ+) (i : Fin 4) : Ideal (Base M) :=
  Ideal.span (Set.range (projectedTileCharge (P := P) M i))

theorem periodBar_mem (M : ℕ+) (j : Fin 3) : axisBar j M ∈ periodPalette M :=
  Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩

theorem geometricFactor_period_eq_zero (M : ℕ+) (j : Fin 3) :
    geometricFactor (chargeCoordinate (periodPalette M) j : Base M) (M : ℕ) = 0 := by
  have hz := rectangleCharge_eq_zero_of_mem (periodBar_mem M j)
  rw [rectangleCharge_eq_prod] at hz
  have he : (∏ k : Fin 3, geometricFactor (chargeCoordinate (periodPalette M) k : Base M)
      ((axisBar j M k : ℕ))) =
      geometricFactor (chargeCoordinate (periodPalette M) j : Base M) (M : ℕ) := by
    rw [Finset.prod_eq_single j]
    · simp only [axisBar_same]
    · intro k _ hkj
      simp [axisBar_other hkj, geometricFactor]
    · simp
  exact he ▸ hz

@[ext] structure Atom (P : Finset (Box 4)) where
  tile : ↥P
  anchor : Site 3
  height : ℕ

def footprintCharge {P : Finset (Box 4)} (M : ℕ+) (i : Fin 4) (a : Atom P) : Base M :=
  faceChargeMonomial (periodPalette M) a.anchor *
    rectangleCharge (periodPalette M) (fun j => (deleteAxisBox i a.tile.val j : ℕ))

def atomCharge {P : Finset (Box 4)} (M : ℕ+) (i : Fin 4) (a : Atom P) : Polynomial (Base M) :=
  Polynomial.C (footprintCharge M i a) * geometricFactor Polynomial.X a.height

theorem footprintCharge_mem_footprintIdeal {P : Finset (Box 4)} (M : ℕ+) (i : Fin 4)
    (a : Atom P) : footprintCharge M i a ∈ footprintIdeal P M i :=
  Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨a.tile, rfl⟩)

/-- Every atom is individually balanced at all literal heights, after
projecting coefficients to the original projected-tile quotient. -/
theorem atomCharge_map_projected_eq_zero {P : Finset (Box 4)} (M : ℕ+) (i : Fin 4)
    (a : Atom P) :
    Polynomial.map (Ideal.Quotient.mk (footprintIdeal P M i)) (atomCharge M i a) = 0 := by
  unfold atomCharge
  rw [Polynomial.map_mul, Polynomial.map_C,
    (Ideal.Quotient.eq_zero_iff_mem).mpr (footprintCharge_mem_footprintIdeal M i a),
    Polynomial.C_0, zero_mul]

@[simp] theorem atomCharge_height_zero {P : Finset (Box 4)} (M : ℕ+) (i : Fin 4)
    (a : Atom P) : atomCharge M i { a with height := 0 } = 0 := by
  simp [atomCharge, geometricFactor]

def rowAtom {P : Finset (Box 4)} (i : Fin 4) (a : Atom P) (j : Fin 3) (k : ℕ) : Atom P :=
  { a with anchor := a.anchor + Pi.single j (((deleteAxisBox i a.tile.val j : ℕ) * k : ℕ) : ℤ) }

def heightUpdate {P : Finset (Box 4)} (i : Fin 4) (a : Atom P) : Atom P :=
  { a with height := a.height + (a.tile.val i : ℕ) }

@[simp] theorem heightUpdate_rowAtom {P : Finset (Box 4)} (i : Fin 4)
    (a : Atom P) (j : Fin 3) (k : ℕ) :
    heightUpdate i (rowAtom i a j k) = rowAtom i (heightUpdate i a) j k := rfl

@[simp] theorem rowAtom_zero {P : Finset (Box 4)} (i : Fin 4) (a : Atom P) (j : Fin 3) :
    rowAtom i a j 0 = a := by
  ext <;> simp [rowAtom]

theorem footprintCharge_rowAtom {P : Finset (Box 4)} (M : ℕ+) (i : Fin 4)
    (a : Atom P) (j : Fin 3) (k : ℕ) :
    footprintCharge M i (rowAtom i a j k) =
      (chargeCoordinate (periodPalette M) j : Base M) ^ ((deleteAxisBox i a.tile.val j : ℕ) * k) *
        footprintCharge M i a := by
  unfold footprintCharge rowAtom
  rw [faceChargeMonomial_add, faceChargeMonomial_axis, zpow_natCast, Units.val_pow_eq_pow_val]
  ring

theorem atomCharge_rowAtom {P : Finset (Box 4)} (M : ℕ+) (i : Fin 4)
    (a : Atom P) (j : Fin 3) (k : ℕ) :
    atomCharge M i (rowAtom i a j k) =
      Polynomial.C ((chargeCoordinate (periodPalette M) j : Base M) ^
        ((deleteAxisBox i a.tile.val j : ℕ) * k)) * atomCharge M i a := by
  unfold atomCharge
  rw [footprintCharge_rowAtom, map_mul]
  exact mul_assoc _ _ _

theorem footprintCharge_row_sum_eq_zero {P : Finset (Box 4)} (M : ℕ+) (i : Fin 4)
    (a : Atom P) (j : Fin 3) (hdiv : (deleteAxisBox i a.tile.val j : ℕ) ∣ (M : ℕ)) :
    (∑ k ∈ Finset.range ((M : ℕ) / (deleteAxisBox i a.tile.val j : ℕ)),
      footprintCharge M i (rowAtom i a j k)) = 0 := by
  let n : ℕ := (deleteAxisBox i a.tile.val j : ℕ)
  let x : Base M := chargeCoordinate (periodPalette M) j
  have hperiod : geometricFactor x (n * ((M : ℕ) / n)) = 0 := by
    rw [Nat.mul_div_cancel' hdiv]
    exact geometricFactor_period_eq_zero M j
  rw [geometricFactor_mul] at hperiod
  simp_rw [footprintCharge_rowAtom]
  rw [← Finset.sum_mul]
  unfold footprintCharge
  rw [rectangleCharge_eq_prod, Fin.prod_univ_succAbove _ j]
  change (∑ k ∈ Finset.range ((M : ℕ) / n), x ^ (n * k)) *
    (faceChargeMonomial (periodPalette M) a.anchor *
      (geometricFactor x n * ∏ k : Fin 2,
        geometricFactor (chargeCoordinate (periodPalette M) (j.succAbove k) : Base M)
          (deleteAxisBox i a.tile.val (j.succAbove k) : ℕ))) = 0
  calc
    _ = faceChargeMonomial (periodPalette M) a.anchor *
        (geometricFactor x n * ∑ k ∈ Finset.range ((M : ℕ) / n), x ^ (n * k)) *
        ∏ k : Fin 2, geometricFactor (chargeCoordinate (periodPalette M) (j.succAbove k) : Base M)
          (deleteAxisBox i a.tile.val (j.succAbove k) : ℕ) := by ring
    _ = 0 := by rw [hperiod, mul_zero, zero_mul]

theorem atomCharge_row_sum_eq_zero {P : Finset (Box 4)} (M : ℕ+) (i : Fin 4)
    (a : Atom P) (j : Fin 3) (hdiv : (deleteAxisBox i a.tile.val j : ℕ) ∣ (M : ℕ)) :
    (∑ k ∈ Finset.range ((M : ℕ) / (deleteAxisBox i a.tile.val j : ℕ)),
      atomCharge M i (rowAtom i a j k)) = 0 := by
  change (∑ k ∈ Finset.range ((M : ℕ) / (deleteAxisBox i a.tile.val j : ℕ)),
    Polynomial.C (footprintCharge M i (rowAtom i a j k)) * geometricFactor Polynomial.X a.height) = 0
  rw [← Finset.sum_mul, ← map_sum, footprintCharge_row_sum_eq_zero M i a j hdiv, map_zero, zero_mul]

/-- Removing the original zero-phase atom leaves a positive row inverse
with exactly the same original type and literal height. -/
theorem atomCharge_row_erase_sum {P : Finset (Box 4)} (M : ℕ+) (i : Fin 4)
    (a : Atom P) (j : Fin 3) (hdiv : (deleteAxisBox i a.tile.val j : ℕ) ∣ (M : ℕ)) :
    (∑ k ∈ (Finset.range ((M : ℕ) / (deleteAxisBox i a.tile.val j : ℕ))).erase 0,
      atomCharge M i (rowAtom i a j k)) = -atomCharge M i a := by
  have hn : 0 < (deleteAxisBox i a.tile.val j : ℕ) := (deleteAxisBox i a.tile.val j).pos
  have hcount : 0 < (M : ℕ) / (deleteAxisBox i a.tile.val j : ℕ) :=
    Nat.div_pos (Nat.le_of_dvd M.pos hdiv) hn
  have hs := Finset.sum_erase_add
    (Finset.range ((M : ℕ) / (deleteAxisBox i a.tile.val j : ℕ)))
    (fun k => atomCharge M i (rowAtom i a j k)) (Finset.mem_range.mpr hcount)
  dsimp only at hs
  rw [rowAtom_zero, atomCharge_row_sum_eq_zero M i a j hdiv] at hs
  exact eq_neg_of_add_eq_zero_left hs

def originalRelation {P : Finset (Box 4)} (M : ℕ+) (i : Fin 4) (R : ↥P) : Polynomial (Base M) :=
  Polynomial.C (rectangleCharge (periodPalette M) (fun j => (deleteAxisBox i R.val j : ℕ))) *
    geometricFactor Polynomial.X (R.val i : ℕ)

def relationIdeal (P : Finset (Box 4)) (M : ℕ+) (i : Fin 4) : Ideal (Polynomial (Base M)) :=
  Ideal.span (Set.range (originalRelation (P := P) M i))

/-- The literal height update has precisely its original array relation,
translated to the given transverse anchor and starting height. -/
theorem atomCharge_heightUpdate_sub {P : Finset (Box 4)} (M : ℕ+) (i : Fin 4) (a : Atom P) :
    atomCharge M i (heightUpdate i a) - atomCharge M i a =
      Polynomial.C (faceChargeMonomial (periodPalette M) a.anchor) * Polynomial.X ^ a.height *
        originalRelation M i a.tile := by
  unfold atomCharge heightUpdate originalRelation footprintCharge
  rw [geometricFactor_add, map_mul]
  ring

theorem atomCharge_heightUpdate_sub_mem {P : Finset (Box 4)} (M : ℕ+) (i : Fin 4) (a : Atom P) :
    atomCharge M i (heightUpdate i a) - atomCharge M i a ∈ relationIdeal P M i := by
  rw [atomCharge_heightUpdate_sub]
  exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨a.tile, rfl⟩)

/-- Only differences of actual typed, anchored, nonnegative-height updates
are included among these additive generators. -/
def heightUpdateGroup (P : Finset (Box 4)) (M : ℕ+) (i : Fin 4) :
    AddSubgroup (Polynomial (Base M)) :=
  AddSubgroup.closure (Set.range (fun a : Atom P =>
    atomCharge M i (heightUpdate i a) - atomCharge M i a))

theorem translated_relation_mem_heightUpdateGroup {P : Finset (Box 4)} (M : ℕ+) (i : Fin 4)
    (R : ↥P) (v : Site 3) (k : ℕ) :
    Polynomial.C (faceChargeMonomial (periodPalette M) v) * Polynomial.X ^ k *
      originalRelation M i R ∈ heightUpdateGroup P M i := by
  have h : atomCharge M i (heightUpdate i ⟨R, v, k⟩) - atomCharge M i ⟨R, v, k⟩ ∈
      heightUpdateGroup P M i := AddSubgroup.subset_closure ⟨⟨R, v, k⟩, rfl⟩
  simpa only [atomCharge_heightUpdate_sub] using h

/-- Arbitrary coefficient-ring elements are reduced to integer sums of
the actual integer-anchor Laurent monomials. -/
theorem coefficient_relation_mem_heightUpdateGroup {P : Finset (Box 4)} (M : ℕ+) (i : Fin 4)
    (R : ↥P) (k : ℕ) (c : Base M) :
    Polynomial.C c * Polynomial.X ^ k * originalRelation M i R ∈ heightUpdateGroup P M i := by
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective c
  refine AddMonoidAlgebra.induction_on
    (p := fun f : LaurentRing 3 =>
      Polynomial.C (Ideal.Quotient.mk (rectangleChargeIdeal (periodPalette M)) f) *
        Polynomial.X ^ k * originalRelation M i R ∈ heightUpdateGroup P M i) f ?_ ?_ ?_
  · intro v
    exact translated_relation_mem_heightUpdateGroup M i R v k
  · intro f g hf hg
    rw [map_add, map_add, add_mul, add_mul]
    exact (heightUpdateGroup P M i).add_mem hf hg
  · intro z f hf
    simpa [Algebra.smul_def, mul_assoc] using (heightUpdateGroup P M i).zsmul_mem hf z

theorem polynomial_relation_mem_heightUpdateGroup {P : Finset (Box 4)} (M : ℕ+) (i : Fin 4)
    (R : ↥P) (p : Polynomial (Base M)) :
    p * originalRelation M i R ∈ heightUpdateGroup P M i := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
      rw [add_mul]
      exact (heightUpdateGroup P M i).add_mem hp hq
  | monomial k c =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial]
      exact coefficient_relation_mem_heightUpdateGroup M i R k c

/-- The original polynomial ideal has exactly the additive relations
generated by actual upward height updates; arbitrary multipliers were
derived from their Laurent and polynomial monomials. -/
theorem heightUpdateGroup_eq_relationIdeal (P : Finset (Box 4)) (M : ℕ+) (i : Fin 4) :
    heightUpdateGroup P M i = (relationIdeal P M i).toAddSubgroup := by
  apply le_antisymm
  · apply (AddSubgroup.closure_le _).mpr
    rintro f ⟨a, rfl⟩
    exact atomCharge_heightUpdate_sub_mem M i a
  · intro f hf
    have hmem (x : Polynomial (Base M)) (hx : x ∈ relationIdeal P M i) :
        ∀ p : Polynomial (Base M), p * x ∈ heightUpdateGroup P M i := by
      induction hx using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨R, rfl⟩ := hx
        exact polynomial_relation_mem_heightUpdateGroup M i R
      | zero =>
        intro p
        simpa only [mul_zero] using (heightUpdateGroup P M i).zero_mem
      | add x y hx hy ihx ihy =>
        intro p
        rw [mul_add]
        exact (heightUpdateGroup P M i).add_mem (ihx p) (ihy p)
      | smul a x hx ih =>
        intro p
        change p * (a * x) ∈ heightUpdateGroup P M i
        rw [← mul_assoc]
        exact ih (p * a)
    simpa only [one_mul] using hmem f hf 1

end ContinuousRectangleTilings.ProjectedArray
