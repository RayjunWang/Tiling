import Theorems.RectangleTilingsChargeStretching
import Mathlib.Algebra.MonoidAlgebra.Lift
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# GCD restrictions on zero-charge boxes

Assign each palette tile to one axis. Evaluate that coordinate at a
primitive root whose order is the assigned side gcd. An empty class
uses evaluation at two, where no positive-length side factor vanishes.
-/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

open scoped BigOperators

/-- Each assignment of tiles to axes must have a class whose side gcd
divides the corresponding width. An empty class has gcd zero. -/
def BoxGCDRestrictions {d : ℕ} (P : Finset (Box d)) (widths : Fin d → ℕ) : Prop :=
  ∀ assign : ↥P → Fin d, ∃ i,
    ((P.attach.filter (fun R => assign R = i)).gcd (fun R => (R.val i : ℕ))) ∣ widths i

private theorem geometricFactor_eq_zero_iff_pow_eq_one {A : Type*} [Field A]
    {t : A} (ht : t ≠ 1) (n : ℕ) :
    geometricFactor t n = 0 ↔ t ^ n = 1 := by
  have he : geometricFactor t n * (t - 1) = t ^ n - 1 := geom_sum_mul t n
  constructor
  · intro h
    rw [h, zero_mul] at he
    exact sub_eq_zero.mp he.symm
  · intro h
    have hz : geometricFactor t n * (t - 1) = 0 := by rw [he, h, sub_self]
    exact (mul_eq_zero.mp hz).resolve_right (sub_ne_zero.mpr ht)

private theorem exists_evaluation_for_assigned_gcd (g : ℕ) (hg : g ≠ 1) :
    ∃ t : ℂ, t ≠ 0 ∧ ∀ n : ℕ, 0 < n → (geometricFactor t n = 0 ↔ g ∣ n) := by
  by_cases hg0 : g = 0
  · subst g
    refine ⟨2, by norm_num, fun n hn => ?_⟩
    have hp : (2 : ℂ) ^ n ≠ 1 := by
      have hp' : (1 : ℕ) < 2 ^ n := one_lt_pow₀ (by norm_num) hn.ne'
      exact_mod_cast (ne_of_gt hp')
    rw [geometricFactor_eq_zero_iff_pow_eq_one (by norm_num : (2 : ℂ) ≠ 1),
      Nat.zero_dvd]
    exact ⟨fun h => (hp h).elim, fun h => (hn.ne' h).elim⟩
  · let t := Complex.exp (2 * Real.pi * Complex.I / (g : ℂ))
    have hroot : IsPrimitiveRoot t g := Complex.isPrimitiveRoot_exp g hg0
    have hg1 : 1 < g := by omega
    exact ⟨t, hroot.ne_zero hg0, fun n _ =>
      (geometricFactor_eq_zero_iff_pow_eq_one (hroot.ne_one hg1) n).trans
        (hroot.pow_eq_one_iff_dvd n)⟩

private def laurentEvaluationCharacter {d : ℕ} {A : Type*} [CommRing A]
    (t : Fin d → Aˣ) : Multiplicative (Site d) →* A where
  toFun u := ((∏ i : Fin d, t i ^ (u.toAdd i) : Aˣ) : A)
  map_one' := by
    change ((∏ i : Fin d, t i ^ (0 : ℤ) : Aˣ) : A) = 1
    simp
  map_mul' u v := by
    change ((∏ i : Fin d, t i ^ (u.toAdd i + v.toAdd i) : Aˣ) : A) =
      ((∏ i : Fin d, t i ^ (u.toAdd i) : Aˣ) : A) *
        ((∏ i : Fin d, t i ^ (v.toAdd i) : Aˣ) : A)
    simp_rw [zpow_add, Finset.prod_mul_distrib, Units.val_mul]

private def laurentEvaluation {d : ℕ} {A : Type*} [CommRing A]
    (t : Fin d → Aˣ) : LaurentRing d →+* A :=
  AddMonoidAlgebra.liftNCRingHom (Int.castRingHom A) (laurentEvaluationCharacter t)
    (fun _ _ => Commute.intCast_left)

private theorem laurentEvaluation_coordinateMonomial {d : ℕ} {A : Type*} [CommRing A]
    (t : Fin d → Aˣ) (i : Fin d) :
    laurentEvaluation t (coordinateMonomial i : LaurentRing d) = (t i : A) := by
  change laurentEvaluation t (latticeMonomial (Pi.single i 1)) = (t i : A)
  unfold laurentEvaluation latticeMonomial
  rw [AddMonoidAlgebra.of_apply, AddMonoidAlgebra.liftNCRingHom_single, map_one, one_mul]
  change ((∏ j : Fin d, t j ^ ((Pi.single i (1 : ℤ) : Site d) j) : Aˣ) : A) = (t i : A)
  have he : (∏ j : Fin d, t j ^ ((Pi.single i (1 : ℤ) : Site d) j)) =
      t i ^ ((Pi.single i (1 : ℤ) : Site d) i) := by
    apply Finset.prod_eq_single i
    · intro j _ hj
      simp [hj]
    · simp
  rw [he]
  simp

private theorem laurentEvaluation_rectangle {d : ℕ} {A : Type*} [CommRing A]
    (t : Fin d → Aˣ) (widths : Fin d → ℕ) :
    laurentEvaluation t (rectangleLaurentPolynomial widths) =
      ∏ i : Fin d, geometricFactor (t i : A) (widths i) := by
  rw [rectangleLaurentPolynomial, map_prod]
  simp_rw [map_geometricFactor, laurentEvaluation_coordinateMonomial]

/-- Every positive-width zero-charge rectangle satisfies all its
partition-gcd restrictions. -/
theorem boxGCDRestrictions_of_rectangleCharge_eq_zero {d : ℕ}
    (P : Finset (Box d)) (widths : Fin d → ℕ) (hpos : ∀ i, 0 < widths i)
    (hz : rectangleCharge P widths = 0) : BoxGCDRestrictions P widths := by
  classical
  intro assign
  let g (i : Fin d) :=
    (P.attach.filter (fun R => assign R = i)).gcd (fun R => (R.val i : ℕ))
  change ∃ i, g i ∣ widths i
  by_contra! hfail
  have hg (i : Fin d) : g i ≠ 1 := by
    intro he
    exact hfail i (he.symm ▸ one_dvd (widths i))
  choose value hvalueNonzero hvalue using fun i => exists_evaluation_for_assigned_gcd (g i) (hg i)
  let t (i : Fin d) : ℂˣ := Units.mk0 (value i) (hvalueNonzero i)
  let eval := laurentEvaluation t
  have hideal : rectangleChargeIdeal P ≤ RingHom.ker eval := by
    apply Ideal.span_le.mpr
    rintro _ ⟨R, hR, rfl⟩
    apply RingHom.mem_ker.mpr
    let S : ↥P := ⟨R, hR⟩
    let i := assign S
    have hclass : S ∈ P.attach.filter (fun T => assign T = i) :=
      Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, rfl⟩
    have hgR : g i ∣ (R i : ℕ) := Finset.gcd_dvd hclass
    change laurentEvaluation t (rectangleLaurentPolynomial (fun j => (R j : ℕ))) = 0
    rw [laurentEvaluation_rectangle]
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    exact (hvalue i _ (R i).property).mpr hgR
  have hmem : rectangleLaurentPolynomial widths ∈ rectangleChargeIdeal P :=
    (Ideal.Quotient.eq_zero_iff_mem).mp hz
  have he : laurentEvaluation t (rectangleLaurentPolynomial widths) = 0 :=
    RingHom.mem_ker.mp (hideal hmem)
  rw [laurentEvaluation_rectangle] at he
  obtain ⟨i, _, hi⟩ := Finset.prod_eq_zero_iff.mp he
  exact hfail i ((hvalue i _ (hpos i)).mp hi)

/-- The same restriction applies to the actual lattice region of any
translated positive-width half-open box. -/
theorem boxGCDRestrictions_of_finiteRegionCharge_eq_zero {d : ℕ}
    (P : Finset (Box d)) (B : HalfOpenLatticeBox d)
    (hpos : ∀ i, B.lower i < B.upper i)
    (hz : finiteRegionCharge P B.finsetCells = 0) :
    BoxGCDRestrictions P (latticeBoxSideLengths B) := by
  have hreg : runGeometryCells B = B.finsetCells := by
    ext u
    rw [mem_runGeometryCells, B.mem_finsetCells_iff]
  have h := finiteRegionCharge_runGeometryBox P B.lower (latticeBoxSideLengths B)
  rw [runGeometryBox_sideLengths_eq B (fun i => (hpos i).le), hreg, hz] at h
  have hcancel : latticeMonomial (-B.lower) * latticeMonomial B.lower = 1 := by
    rw [← latticeMonomial_add, neg_add_cancel]
    exact map_one (AddMonoidAlgebra.of ℤ (Site d))
  apply boxGCDRestrictions_of_rectangleCharge_eq_zero P (latticeBoxSideLengths B)
  · intro i
    change 0 < (B.upper i - B.lower i).toNat
    have hi := hpos i
    omega
  · let mk := Ideal.Quotient.mk (rectangleChargeIdeal P)
    calc
      rectangleCharge P (latticeBoxSideLengths B) =
          mk (latticeMonomial (-B.lower)) *
            (mk (latticeMonomial B.lower) * rectangleCharge P (latticeBoxSideLengths B)) := by
        rw [← mul_assoc, ← map_mul, hcancel, map_one, one_mul]
      _ = 0 := by rw [← h, mul_zero]

end ContinuousRectangleTilings
