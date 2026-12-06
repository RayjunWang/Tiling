import Theorems.RectangleTilingsArrayCharge
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.RingTheory.Localization.Ideal
import Mathlib.Algebra.MonoidAlgebra.Lift

/-!
# Saturation of the positive-height array presentation

The original array ideal is saturated under multiplication by the height
variable. Only the transverse period rods are imposed; no normal period
relation is added. Its polynomial quotient therefore injects into the
corresponding Laurent quotient.
-/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings.ProjectedArray

open scoped BigOperators

def footprintPolynomialIdeal (P : Finset (Box 4)) (M : ℕ+) (i : Fin 4) :
    Ideal (Polynomial (Base M)) := (footprintIdeal P M i).map Polynomial.C

instance relationIdeal_isTwoSided (P : Finset (Box 4)) (M : ℕ+) (i : Fin 4) :
    (relationIdeal P M i).IsTwoSided := by
  constructor
  intro a b ha
  have he : a * b = b * a := by ring
  rw [he]
  exact (relationIdeal P M i).mul_mem_left b ha

theorem relationIdeal_le_footprintPolynomialIdeal (P : Finset (Box 4)) (M : ℕ+) (i : Fin 4) :
    relationIdeal P M i ≤ footprintPolynomialIdeal P M i := by
  apply Ideal.span_le.mpr
  rintro f ⟨R, rfl⟩
  change Polynomial.C (projectedTileCharge M i R) *
    geometricFactor Polynomial.X (R.val i : ℕ) ∈ footprintPolynomialIdeal P M i
  have hc : Polynomial.C (projectedTileCharge M i R) ∈ footprintPolynomialIdeal P M i :=
    Ideal.mem_map_of_mem _ (Ideal.subset_span ⟨R, rfl⟩)
  convert (footprintPolynomialIdeal P M i).mul_mem_left
    (geometricFactor Polynomial.X (R.val i : ℕ)) hc using 1
  ring

theorem footprintPolynomialIdeal_X_pow_cancel {P : Finset (Box 4)} (M : ℕ+) (i : Fin 4)
    (n : ℕ) (f : Polynomial (Base M))
    (hf : Polynomial.X ^ n * f ∈ footprintPolynomialIdeal P M i) :
    f ∈ footprintPolynomialIdeal P M i := by
  apply Ideal.mem_map_C_iff.mpr
  intro k
  have h := Ideal.mem_map_C_iff.mp hf (k + n)
  simpa only [Polynomial.coeff_X_pow_mul] using h

/-- The normal common-length geometric factor kills the entire extended
projected-tile ideal modulo the original array relations. -/
theorem geometricFactor_mul_mem_relationIdeal {P : Finset (Box 4)} (M : ℕ+) (i : Fin 4)
    (hM : ∀ R ∈ P, (R i : ℕ) ∣ (M : ℕ)) (f : Polynomial (Base M))
    (hf : f ∈ footprintPolynomialIdeal P M i) :
    geometricFactor Polynomial.X (M : ℕ) * f ∈ relationIdeal P M i := by
  have hcoeff (c : Base M) (hc : c ∈ footprintIdeal P M i) :
      geometricFactor Polynomial.X (M : ℕ) * Polynomial.C c ∈ relationIdeal P M i := by
    induction hc using Submodule.span_induction with
    | mem c hc =>
      obtain ⟨R, rfl⟩ := hc
      obtain ⟨q, hq⟩ := geometricFactor_dvd_of_dvd (Polynomial.X : Polynomial (Base M))
        (hM R.val R.property)
      have hrel : originalRelation M i R ∈ relationIdeal P M i :=
        Ideal.subset_span ⟨R, rfl⟩
      convert (relationIdeal P M i).mul_mem_left q hrel using 1
      unfold originalRelation
      rw [hq]
      ring
    | zero => simpa only [Polynomial.C_0, mul_zero] using (relationIdeal P M i).zero_mem
    | add c d hc hd ihc ihd =>
      rw [map_add, mul_add]
      exact (relationIdeal P M i).add_mem ihc ihd
    | smul a c hc ih =>
      change geometricFactor Polynomial.X (M : ℕ) * Polynomial.C (a * c) ∈ relationIdeal P M i
      rw [map_mul]
      convert (relationIdeal P M i).mul_mem_left (Polynomial.C a) ih using 1
      ring
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨c, hc, rfl⟩ := hf
    exact hcoeff c hc
  | zero => simpa only [mul_zero] using (relationIdeal P M i).zero_mem
  | add f g hf hg ihf ihg =>
    rw [mul_add]
    exact (relationIdeal P M i).add_mem ihf ihg
  | smul p f hf ih =>
    change geometricFactor Polynomial.X (M : ℕ) * (p * f) ∈ relationIdeal P M i
    convert (relationIdeal P M i).mul_mem_left p ih using 1
    ring

/-- Multiplication by X^M is the identity on the projected-coefficient
part modulo the original array ideal. -/
theorem X_period_sub_mul_mem_relationIdeal {P : Finset (Box 4)} (M : ℕ+) (i : Fin 4)
    (hM : ∀ R ∈ P, (R i : ℕ) ∣ (M : ℕ)) (f : Polynomial (Base M))
    (hf : f ∈ footprintPolynomialIdeal P M i) :
    (Polynomial.X ^ (M : ℕ) - 1) * f ∈ relationIdeal P M i := by
  have h := geometricFactor_mul_mem_relationIdeal M i hM f hf
  convert (relationIdeal P M i).mul_mem_left (Polynomial.X - 1) h using 1
  rw [← geom_sum_mul, ← geometricFactor]
  ring

theorem X_mul_mem_relationIdeal_iff {P : Finset (Box 4)} (M : ℕ+) (i : Fin 4)
    (hM : ∀ R ∈ P, (R i : ℕ) ∣ (M : ℕ)) (f : Polynomial (Base M)) :
    Polynomial.X * f ∈ relationIdeal P M i ↔ f ∈ relationIdeal P M i := by
  constructor
  · intro hXf
    have hfoot : f ∈ footprintPolynomialIdeal P M i := by
      apply footprintPolynomialIdeal_X_pow_cancel M i 1 f
      simpa only [pow_one] using relationIdeal_le_footprintPolynomialIdeal P M i hXf
    have hperiod := X_period_sub_mul_mem_relationIdeal M i hM f hfoot
    have hp : Polynomial.X ^ (M : ℕ) * f ∈ relationIdeal P M i := by
      have he : Polynomial.X ^ (M : ℕ) * f =
          Polynomial.X ^ ((M : ℕ) - 1) * (Polynomial.X * f) := by
        rw [← mul_assoc, ← pow_succ, Nat.sub_add_cancel (show 1 ≤ (M : ℕ) from M.pos)]
      rw [he]
      exact (relationIdeal P M i).mul_mem_left _ hXf
    have hd := (relationIdeal P M i).sub_mem hp hperiod
    convert hd using 1
    ring
  · exact (relationIdeal P M i).mul_mem_left Polynomial.X

/-- No relation can be created by translating a positive-height polynomial
upward through any finite number of literal levels. -/
theorem X_pow_mul_mem_relationIdeal_iff {P : Finset (Box 4)} (M : ℕ+) (i : Fin 4)
    (hM : ∀ R ∈ P, (R i : ℕ) ∣ (M : ℕ)) (n : ℕ) (f : Polynomial (Base M)) :
    Polynomial.X ^ n * f ∈ relationIdeal P M i ↔ f ∈ relationIdeal P M i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', mul_assoc, X_mul_mem_relationIdeal_iff M i hM, ih]

def laurentRelationIdeal (P : Finset (Box 4)) (M : ℕ+) (i : Fin 4) :
    Ideal (LaurentPolynomial (Base M)) := (relationIdeal P M i).map Polynomial.toLaurent

instance laurentRelationIdeal_isTwoSided (P : Finset (Box 4)) (M : ℕ+) (i : Fin 4) :
    (laurentRelationIdeal P M i).IsTwoSided := by
  constructor
  intro a b ha
  have he : a * b = b * a := by ring
  rw [he]
  exact (laurentRelationIdeal P M i).mul_mem_left b ha

/-- Localizing the height variable creates no new polynomial relation. -/
theorem toLaurent_mem_relationIdeal_iff {P : Finset (Box 4)} (M : ℕ+) (i : Fin 4)
    (hM : ∀ R ∈ P, (R i : ℕ) ∣ (M : ℕ)) (f : Polynomial (Base M)) :
    Polynomial.toLaurent f ∈ laurentRelationIdeal P M i ↔ f ∈ relationIdeal P M i := by
  have hloc := IsLocalization.algebraMap_mem_map_algebraMap_iff
    (Submonoid.powers (Polynomial.X : Polynomial (Base M)))
    (LaurentPolynomial (Base M)) (relationIdeal P M i) f
  change Polynomial.toLaurent f ∈ laurentRelationIdeal P M i ↔
    ∃ p ∈ Submonoid.powers (Polynomial.X : Polynomial (Base M)), p * f ∈ relationIdeal P M i at hloc
  rw [hloc]
  constructor
  · rintro ⟨p, ⟨n, rfl⟩, hp⟩
    exact (X_pow_mul_mem_relationIdeal_iff M i hM n f).mp hp
  · intro hf
    exact ⟨1, Submonoid.one_mem _, by simpa only [one_mul] using hf⟩

/-- The positive polynomial quotient embeds in the original-height
Laurent presentation, without adding a normal period relation. -/
def positiveToLaurentQuotient (P : Finset (Box 4)) (M : ℕ+) (i : Fin 4) :
    (Polynomial (Base M) ⧸ relationIdeal P M i) →+*
      (LaurentPolynomial (Base M) ⧸ laurentRelationIdeal P M i) :=
  Ideal.Quotient.lift (relationIdeal P M i)
    ((Ideal.Quotient.mk (laurentRelationIdeal P M i)).comp Polynomial.toLaurent)
    (fun _ hf => (Ideal.Quotient.eq_zero_iff_mem).mpr (Ideal.mem_map_of_mem _ hf))

@[simp] theorem positiveToLaurentQuotient_mk (P : Finset (Box 4)) (M : ℕ+) (i : Fin 4)
    (f : Polynomial (Base M)) :
    positiveToLaurentQuotient P M i (Ideal.Quotient.mk (relationIdeal P M i) f) =
      Ideal.Quotient.mk (laurentRelationIdeal P M i) (Polynomial.toLaurent f) := rfl

theorem positiveToLaurentQuotient_injective {P : Finset (Box 4)} (M : ℕ+) (i : Fin 4)
    (hM : ∀ R ∈ P, (R i : ℕ) ∣ (M : ℕ)) :
    Function.Injective (positiveToLaurentQuotient P M i) := by
  intro x y h
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective x
  obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective y
  rw [positiveToLaurentQuotient_mk, positiveToLaurentQuotient_mk, Ideal.Quotient.eq,
    ← map_sub, toLaurent_mem_relationIdeal_iff M i hM] at h
  exact Ideal.Quotient.eq.mpr h

theorem positive_relation_of_laurent_eq {P : Finset (Box 4)} (M : ℕ+) (i : Fin 4)
    (hM : ∀ R ∈ P, (R i : ℕ) ∣ (M : ℕ)) (f g : Polynomial (Base M))
    (heq : Ideal.Quotient.mk (laurentRelationIdeal P M i) (Polynomial.toLaurent f) =
      Ideal.Quotient.mk (laurentRelationIdeal P M i) (Polynomial.toLaurent g)) :
    g - f ∈ relationIdeal P M i := by
  apply (toLaurent_mem_relationIdeal_iff M i hM (g - f)).mp
  rw [map_sub]
  exact Ideal.Quotient.eq.mp heq.symm

private def baseHeightMonomialHom (M : ℕ+) (i : Fin 4) :
    Multiplicative (Site 4) →* LaurentPolynomial (Base M) where
  toFun u := AddMonoidAlgebra.single (u.toAdd i)
    (faceChargeMonomial (periodPalette M) (Fin.removeNth i u.toAdd))
  map_one' := by
    change AddMonoidAlgebra.single (0 : ℤ) (Ideal.Quotient.mk
      (rectangleChargeIdeal (periodPalette M)) (latticeMonomial (0 : Site 3))) = 1
    have h : latticeMonomial (0 : Site 3) = 1 := map_one (AddMonoidAlgebra.of ℤ (Site 3))
    rw [h, map_one]
    rfl
  map_mul' u v := by
    rw [AddMonoidAlgebra.single_mul_single]
    change AddMonoidAlgebra.single (u.toAdd i + v.toAdd i)
      (faceChargeMonomial (periodPalette M) (Fin.removeNth i u.toAdd + Fin.removeNth i v.toAdd)) = _
    rw [faceChargeMonomial_add]

/-- Split a real four-dimensional Laurent charge into its literal height
exponent and its transverse coefficient in the period base. -/
def baseHeightLaurentHom (M : ℕ+) (i : Fin 4) :
    LaurentRing 4 →+* LaurentPolynomial (Base M) :=
  AddMonoidAlgebra.liftNCRingHom (Int.castRingHom _) (baseHeightMonomialHom M i)
    (fun _ _ => Commute.intCast_left)

theorem baseHeightLaurentHom_monomial (M : ℕ+) (i : Fin 4) (u : Site 4) :
    baseHeightLaurentHom M i (latticeMonomial u) =
      LaurentPolynomial.C (faceChargeMonomial (periodPalette M) (Fin.removeNth i u)) *
        LaurentPolynomial.T (u i) := by
  unfold baseHeightLaurentHom latticeMonomial
  rw [AddMonoidAlgebra.of_apply, AddMonoidAlgebra.liftNCRingHom_single, map_one, one_mul]
  exact LaurentPolynomial.single_eq_C_mul_T _ _

theorem baseHeightLaurentHom_transverse (M : ℕ+) (i : Fin 4) (j : Fin 3) :
    baseHeightLaurentHom M i (coordinateMonomial (i.succAbove j) : LaurentRing 4) =
      LaurentPolynomial.C (chargeCoordinate (periodPalette M) j : Base M) := by
  change baseHeightLaurentHom M i (latticeMonomial (Pi.single (i.succAbove j) 1)) = _
  rw [← insertZeroSite_single, baseHeightLaurentHom_monomial, insertZeroSite_apply_normal,
    LaurentPolynomial.T_zero, mul_one]
  have he : Fin.removeNth i (insertZeroSite i (Pi.single j 1)) = Pi.single j 1 := by
    funext k
    exact insertZeroSite_apply_transverse i (Pi.single j 1) k
  rw [he]
  rfl

theorem baseHeightLaurentHom_normal (M : ℕ+) (i : Fin 4) :
    baseHeightLaurentHom M i (coordinateMonomial i : LaurentRing 4) = LaurentPolynomial.T 1 := by
  change baseHeightLaurentHom M i (latticeMonomial (Pi.single i 1)) = _
  rw [baseHeightLaurentHom_monomial]
  have he : Fin.removeNth (α := fun _ : Fin 4 => ℤ) i (Pi.single i (1 : ℤ) : Site 4) = (0 : Site 3) := by
    funext j
    simp [Fin.removeNth, Fin.succAbove_ne]
  rw [he]
  have hz : faceChargeMonomial (periodPalette M) (0 : Site 3) = 1 := by
    change Ideal.Quotient.mk _ (latticeMonomial (0 : Site 3)) = 1
    rw [show latticeMonomial (0 : Site 3) = 1 from map_one (AddMonoidAlgebra.of ℤ (Site 3)), map_one]
  simp only [hz, map_one, one_mul, Pi.single_eq_same]

theorem baseHeightLaurentHom_rectangle (M : ℕ+) (i : Fin 4) (side : Fin 4 → ℕ) :
    baseHeightLaurentHom M i (rectangleLaurentPolynomial side) =
      geometricFactor (LaurentPolynomial.T 1) (side i) *
        LaurentPolynomial.C (rectangleCharge (periodPalette M) (fun j => side (i.succAbove j))) := by
  rw [rectangleLaurentPolynomial, map_prod, Fin.prod_univ_succAbove _ i,
    map_geometricFactor, baseHeightLaurentHom_normal]
  congr 1
  rw [rectangleCharge_eq_prod, map_prod]
  apply Finset.prod_congr rfl
  intro j _
  rw [map_geometricFactor, baseHeightLaurentHom_transverse, ← map_geometricFactor]

theorem baseHeightLaurentHom_tile {P : Finset (Box 4)} (M : ℕ+) (i : Fin 4) (R : ↥P) :
    baseHeightLaurentHom M i (rectangleLaurentPolynomial (fun j => (R.val j : ℕ))) =
      Polynomial.toLaurent (originalRelation M i R) := by
  rw [baseHeightLaurentHom_rectangle, originalRelation, map_mul, Polynomial.toLaurent_C,
    map_geometricFactor, Polynomial.toLaurent_X]
  unfold deleteAxisBox
  ring

/-- The actual original four-dimensional charge quotient maps to the
period-base Laurent array presentation. -/
def regionChargeToArrayLaurent (P : Finset (Box 4)) (M : ℕ+) (i : Fin 4) :
    RectangleChargeRing P →+* (LaurentPolynomial (Base M) ⧸ laurentRelationIdeal P M i) :=
  Ideal.Quotient.lift (rectangleChargeIdeal P)
    ((Ideal.Quotient.mk (laurentRelationIdeal P M i)).comp (baseHeightLaurentHom M i)) (by
      intro f hf
      have hle : rectangleChargeIdeal P ≤ RingHom.ker
          ((Ideal.Quotient.mk (laurentRelationIdeal P M i)).comp (baseHeightLaurentHom M i)) := by
        apply Ideal.span_le.mpr
        rintro _ ⟨R, hR, rfl⟩
        change Ideal.Quotient.mk (laurentRelationIdeal P M i)
          (baseHeightLaurentHom M i (rectangleLaurentPolynomial (fun j => (R j : ℕ)))) = 0
        rw [baseHeightLaurentHom_tile M i (⟨R, hR⟩ : ↥P)]
        apply Ideal.Quotient.eq_zero_iff_mem.mpr
        exact Ideal.mem_map_of_mem _ (Ideal.subset_span ⟨⟨R, hR⟩, rfl⟩)
      exact RingHom.mem_ker.mp (hle hf))

@[simp] theorem regionChargeToArrayLaurent_mk (P : Finset (Box 4)) (M : ℕ+) (i : Fin 4)
    (f : LaurentRing 4) :
    regionChargeToArrayLaurent P M i (Ideal.Quotient.mk (rectangleChargeIdeal P) f) =
      Ideal.Quotient.mk (laurentRelationIdeal P M i) (baseHeightLaurentHom M i f) := rfl

theorem regionChargeToArrayLaurent_finiteRegion (P : Finset (Box 4)) (M : ℕ+) (i : Fin 4)
    (U : Finset (Site 4)) :
    regionChargeToArrayLaurent P M i (finiteRegionCharge P U) =
      Ideal.Quotient.mk (laurentRelationIdeal P M i)
        (∑ u ∈ U, LaurentPolynomial.C (faceChargeMonomial (periodPalette M) (Fin.removeNth i u)) *
          LaurentPolynomial.T (u i)) := by
  rw [finiteRegionCharge, map_sum, map_sum]
  apply Finset.sum_congr rfl
  intro u _
  rw [regionChargeToArrayLaurent_mk, baseHeightLaurentHom_monomial]

/-- The literal unscaled array prism, with transverse original-tile sides
and normal interval [0,height). Height zero is genuinely empty. -/
def atomRegion {P : Finset (Box 4)} (i : Fin 4) (a : Atom P) : Finset (Site 4) :=
  runGeometryCells (runGeometryBox (insertZeroSite i a.anchor)
    (Fin.insertNth (α := fun _ : Fin 4 => ℕ) i a.height
      (fun j => (deleteAxisBox i a.tile.val j : ℕ))))

/-- An actual array prism has precisely the positive-height polynomial
charge defined in the array presentation. -/
theorem regionChargeToArrayLaurent_atomRegion {P : Finset (Box 4)} (M : ℕ+) (i : Fin 4)
    (a : Atom P) :
    regionChargeToArrayLaurent P M i (finiteRegionCharge P (atomRegion i a)) =
      Ideal.Quotient.mk (laurentRelationIdeal P M i) (Polynomial.toLaurent (atomCharge M i a)) := by
  rw [atomRegion, finiteRegionCharge_runGeometryBox, map_mul,
    regionChargeToArrayLaurent_mk, rectangleCharge, regionChargeToArrayLaurent_mk,
    ← map_mul]
  congr 1
  rw [baseHeightLaurentHom_monomial, insertZeroSite_apply_normal,
    LaurentPolynomial.T_zero, mul_one, baseHeightLaurentHom_rectangle]
  have he : Fin.removeNth i (insertZeroSite i a.anchor) = a.anchor := by
    funext j
    exact insertZeroSite_apply_transverse i a.anchor j
  rw [he]
  simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
  rw [atomCharge, footprintCharge, map_mul, Polynomial.toLaurent_C,
    map_geometricFactor, Polynomial.toLaurent_X, map_mul]
  ring

/-- Actual original-charge equality of literal array prisms supplies an
original polynomial relation, hence a finite update relation. -/
theorem positive_relation_of_atomRegion_charge_eq {P : Finset (Box 4)} (M : ℕ+) (i : Fin 4)
    (hM : ∀ R ∈ P, (R i : ℕ) ∣ (M : ℕ)) (a b : Atom P)
    (heq : finiteRegionCharge P (atomRegion i a) = finiteRegionCharge P (atomRegion i b)) :
    atomCharge M i b - atomCharge M i a ∈ relationIdeal P M i := by
  apply positive_relation_of_laurent_eq M i hM
  rw [← regionChargeToArrayLaurent_atomRegion, ← regionChargeToArrayLaurent_atomRegion, heq]

/-- Finite signed equality of actual literal array-region charges already
has a relation in the positive polynomial presentation. -/
theorem positive_relation_of_atomRegions_charge_zero {P : Finset (Box 4)} {ι : Type*}
    (M : ℕ+) (i : Fin 4) (hM : ∀ R ∈ P, (R i : ℕ) ∣ (M : ℕ))
    (s : Finset ι) (a : ι → Atom P) (coeff : ι → ℤ)
    (hzero : (∑ r ∈ s, coeff r • finiteRegionCharge P (atomRegion i (a r))) = 0) :
    (∑ r ∈ s, coeff r • atomCharge M i (a r)) ∈ relationIdeal P M i := by
  have h := congrArg (regionChargeToArrayLaurent P M i) hzero
  rw [map_sum, map_zero] at h
  simp_rw [map_zsmul, regionChargeToArrayLaurent_atomRegion] at h
  apply (toLaurent_mem_relationIdeal_iff M i hM _).mp
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  rw [map_sum, map_sum]
  simpa only [map_zsmul] using h

/-- Any Laurent relation becomes a genuine polynomial relation after one
finite upward translation, with the chosen translation retained exactly. -/
theorem exists_positive_relation_of_laurent_relation {P : Finset (Box 4)} (M : ℕ+) (i : Fin 4)
    (hM : ∀ R ∈ P, (R i : ℕ) ∣ (M : ℕ)) (f : LaurentPolynomial (Base M))
    (hf : f ∈ laurentRelationIdeal P M i) :
    ∃ (n : ℕ) (p : Polynomial (Base M)),
      Polynomial.toLaurent p = f * LaurentPolynomial.T (n : ℤ) ∧ p ∈ relationIdeal P M i := by
  obtain ⟨n, p, hp⟩ := LaurentPolynomial.exists_T_pow f
  refine ⟨n, p, hp, (toLaurent_mem_relationIdeal_iff M i hM p).mp ?_⟩
  rw [hp]
  convert (laurentRelationIdeal P M i).mul_mem_left (LaurentPolynomial.T (n : ℤ)) hf using 1
  ring

/-- A true four-dimensional original-tile relation yields a finite
positive-height polynomial relation after translating all heights upward. -/
theorem exists_positive_relation_of_original_relation {P : Finset (Box 4)} (M : ℕ+) (i : Fin 4)
    (hM : ∀ R ∈ P, (R i : ℕ) ∣ (M : ℕ)) (f : LaurentRing 4)
    (hf : Ideal.Quotient.mk (rectangleChargeIdeal P) f = 0) :
    ∃ (n : ℕ) (p : Polynomial (Base M)),
      Polynomial.toLaurent p = baseHeightLaurentHom M i f * LaurentPolynomial.T (n : ℤ) ∧
        p ∈ relationIdeal P M i := by
  have h := congrArg (regionChargeToArrayLaurent P M i) hf
  rw [regionChargeToArrayLaurent_mk, map_zero] at h
  exact exists_positive_relation_of_laurent_relation M i hM _ (Ideal.Quotient.eq_zero_iff_mem.mp h)

end ContinuousRectangleTilings.ProjectedArray
