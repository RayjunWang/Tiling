import Theorems.RectangleTilingsAnnihilator
import Theorems.RectangleTilingsReindex
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Algebraic compression of rectangular runs

Contiguous interval sums compress exactly, without a coprimality condition.
Pairwise annihilation removes every product term containing two long runs.
-/

set_option autoImplicit false

namespace ContinuousRectangleTilings

open scoped BigOperators

/-- Consecutive blocks of length m give one contiguous interval of length mL. -/
theorem geometricFactor_mul {A : Type*} [CommSemiring A] (x : A) (m L : ℕ) :
    geometricFactor x (m * L) =
      geometricFactor x m * ∑ j ∈ Finset.range L, x ^ (m * j) := by
  induction L with
  | zero => simp [geometricFactor]
  | succ L ih =>
    rw [Nat.mul_succ, geometricFactor_add, ih, Finset.sum_range_succ]
    ring

/-- A finite product has only its constant and linear terms when any two
distinct correction factors annihilate each other. -/
theorem prod_add_eq_prod_add_sum_of_pairwise_mul_eq_zero
    {ι A : Type*} [DecidableEq ι] [CommSemiring A] (s : Finset ι) (a b : ι → A)
    (hzero : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → b i * b j = 0) :
    (∏ i ∈ s, (a i + b i)) = (∏ i ∈ s, a i) +
      ∑ i ∈ s, b i * ∏ j ∈ s.erase i, a j := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have hsub : ∀ j ∈ s, ∀ k ∈ s, j ≠ k → b j * b k = 0 := by
      intro j hj k hk hjk
      exact hzero j (Finset.mem_insert_of_mem hj) k (Finset.mem_insert_of_mem hk) hjk
    have hcross : b i * (∑ j ∈ s, b j * ∏ k ∈ s.erase j, a k) = 0 := by
      rw [Finset.mul_sum]
      apply Finset.sum_eq_zero
      intro j hj
      rw [← mul_assoc, hzero i (Finset.mem_insert_self _ _) j (Finset.mem_insert_of_mem hj)
        (by intro h; subst j; exact hi hj), zero_mul]
    have herase (j : ι) (hj : j ∈ s) :
        (∏ k ∈ (insert i s).erase j, a k) = a i * ∏ k ∈ s.erase j, a k := by
      rw [Finset.erase_insert_of_ne (by intro h; subst j; exact hi hj), Finset.prod_insert]
      exact fun h => hi (Finset.mem_of_mem_erase h)
    have hsum : (∑ j ∈ s, b j * ∏ k ∈ (insert i s).erase j, a k) =
        a i * (∑ j ∈ s, b j * ∏ k ∈ s.erase j, a k) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j hj
      rw [herase j hj]
      ring
    rw [Finset.prod_insert hi, ih hsub, Finset.prod_insert hi, Finset.sum_insert hi]
    rw [hsum]
    calc
      _ = a i * (∏ j ∈ s, a j) + b i * (∏ j ∈ s, a j) +
          a i * (∑ j ∈ s, b j * ∏ k ∈ s.erase j, a k) +
          b i * (∑ j ∈ s, b j * ∏ k ∈ s.erase j, a k) := by ring
      _ = _ := by rw [hcross, Finset.erase_insert hi]; ring

/-- The common-length factors annihilate on any two distinct axes in dimension four. -/
theorem TwoAxisCondition.twoAxisCharge_eq_zero_of_ne {palette : Finset (Box 4)}
    (hP : TwoAxisCondition palette) (i j : Fin 4) (hij : i ≠ j) (M : ℕ)
    (hM : ∀ R ∈ palette, ∀ k : Fin 4, (R k : ℕ) ∣ M) :
    geometricFactor (chargeCoordinate palette i : RectangleChargeRing palette) M *
      geometricFactor (chargeCoordinate palette j : RectangleChargeRing palette) M = 0 := by
  obtain ⟨e, he0, he1⟩ := exists_two_axis_reindex i j hij
  change e (0 : Fin 4) = i at he0
  change e (1 : Fin 4) = j at he1
  simpa only [he0, he1] using hP.twoAxisCharge_eq_zero e M hM

/-- Exact charge expansion into a compact core and four one-direction runs.
All terms with two long factors vanish by the two-axis condition. -/
theorem TwoAxisCondition.rectangleCharge_core_add_single_runs {palette : Finset (Box 4)}
    (hP : TwoAxisCondition palette) (M : ℕ)
    (hM : ∀ R ∈ palette, ∀ i : Fin 4, (R i : ℕ) ∣ M)
    (r k : Fin 4 → ℕ) :
    rectangleCharge palette (fun i => r i + M * k i) = rectangleCharge palette r +
      ∑ i : Fin 4,
        ((chargeCoordinate palette i : RectangleChargeRing palette) ^ r i *
          geometricFactor (chargeCoordinate palette i : RectangleChargeRing palette) (M * k i)) *
          ∏ j ∈ (Finset.univ : Finset (Fin 4)).erase i,
            geometricFactor (chargeCoordinate palette j : RectangleChargeRing palette) (r j) := by
  classical
  let a (i : Fin 4) : RectangleChargeRing palette :=
    geometricFactor (chargeCoordinate palette i : RectangleChargeRing palette) (r i)
  let b (i : Fin 4) : RectangleChargeRing palette :=
    (chargeCoordinate palette i : RectangleChargeRing palette) ^ r i *
      geometricFactor (chargeCoordinate palette i : RectangleChargeRing palette) (M * k i)
  have hzero (i j : Fin 4) (hij : i ≠ j) : b i * b j = 0 := by
    obtain ⟨u, hu⟩ := geometricFactor_dvd_of_dvd
      (chargeCoordinate palette i : RectangleChargeRing palette) (show M ∣ M * k i from ⟨k i, rfl⟩)
    obtain ⟨v, hv⟩ := geometricFactor_dvd_of_dvd
      (chargeCoordinate palette j : RectangleChargeRing palette) (show M ∣ M * k j from ⟨k j, rfl⟩)
    dsimp [b]
    rw [hu, hv]
    calc
      _ = (geometricFactor (chargeCoordinate palette i : RectangleChargeRing palette) M *
          geometricFactor (chargeCoordinate palette j : RectangleChargeRing palette) M) *
          (((chargeCoordinate palette i : RectangleChargeRing palette) ^ r i * u) *
            ((chargeCoordinate palette j : RectangleChargeRing palette) ^ r j * v)) := by ring
      _ = 0 := by rw [hP.twoAxisCharge_eq_zero_of_ne i j hij M hM, zero_mul]
  rw [rectangleCharge_eq_prod, rectangleCharge_eq_prod]
  simp_rw [geometricFactor_add]
  exact prod_add_eq_prod_add_sum_of_pairwise_mul_eq_zero Finset.univ a b
    (fun i _ j _ hij => hzero i j hij)

theorem rectangleCharge_update_eq {d : ℕ} (palette : Finset (Box d))
    (r : Fin d → ℕ) (i : Fin d) (L : ℕ) :
    rectangleCharge palette (Function.update r i L) =
      geometricFactor (chargeCoordinate palette i : RectangleChargeRing palette) L *
        ∏ j ∈ (Finset.univ : Finset (Fin d)).erase i,
          geometricFactor (chargeCoordinate palette j : RectangleChargeRing palette) (r j) := by
  classical
  rw [rectangleCharge_eq_prod, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
  rw [Function.update_self]
  congr 1
  apply Finset.prod_congr rfl
  intro j hj
  rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]

/-- The surviving correction terms are precisely charges of literal
single-axis M-divisible runs, translated by the compact core's endpoint. -/
theorem TwoAxisCondition.rectangleCharge_core_add_runCharges {palette : Finset (Box 4)}
    (hP : TwoAxisCondition palette) (M : ℕ)
    (hM : ∀ R ∈ palette, ∀ i : Fin 4, (R i : ℕ) ∣ M)
    (r k : Fin 4 → ℕ) :
    rectangleCharge palette (fun i => r i + M * k i) = rectangleCharge palette r +
      ∑ i : Fin 4, (chargeCoordinate palette i : RectangleChargeRing palette) ^ r i *
        rectangleCharge palette (Function.update r i (M * k i)) := by
  rw [hP.rectangleCharge_core_add_single_runs M hM r k]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [rectangleCharge_update_eq]
  ring

end ContinuousRectangleTilings
