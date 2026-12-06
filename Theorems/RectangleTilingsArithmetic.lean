import Definitions.Def_ContinuousRectangleTilings20261201
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Data.Nat.PrimeFin

/-!
# The finite arithmetic test for a rectangle palette

These lemmas formalize manuscript lines 58--63. Volume gcd one forces gcd
one on each individual axis. Consequently the two-axis condition need only
be checked at primes occurring among the finitely many side lengths.
-/

set_option autoImplicit false

namespace ContinuousRectangleTilings

open scoped BigOperators

theorem side_dvd_volume {d : ℕ} (R : Box d) (i : Fin d) :
    (R i : ℕ) ∣ volume R := by
  exact Finset.dvd_prod_of_mem (fun j : Fin d => (R j : ℕ)) (Finset.mem_univ i)

theorem axis_gcd_dvd_volume_gcd {d : ℕ} (palette : Finset (Box d)) (i : Fin d) :
    palette.gcd (fun R => (R i : ℕ)) ∣ palette.gcd volume := by
  apply Finset.dvd_gcd
  intro R hR
  exact (Finset.gcd_dvd hR).trans (side_dvd_volume R i)

theorem VolumeGCDOne.axis_gcd_eq_one {d : ℕ} {palette : Finset (Box d)}
    (hV : VolumeGCDOne palette) (i : Fin d) :
    palette.gcd (fun R => (R i : ℕ)) = 1 := by
  apply Nat.dvd_one.mp
  have h := axis_gcd_dvd_volume_gcd palette i
  rw [show palette.gcd volume = 1 from hV] at h
  exact h

theorem VolumeGCDOne.exists_axis_not_dvd {d : ℕ} {palette : Finset (Box d)}
    (hV : VolumeGCDOne palette) (i : Fin d) {p : ℕ} (hp : Nat.Prime p) :
    ∃ R ∈ palette, ¬ p ∣ (R i : ℕ) := by
  classical
  by_contra h
  have hall : ∀ R ∈ palette, p ∣ (R i : ℕ) := by
    intro R hR
    by_contra hRnot
    exact h ⟨R, hR, hRnot⟩
  have hdiv : p ∣ palette.gcd (fun R => (R i : ℕ)) := Finset.dvd_gcd hall
  rw [hV.axis_gcd_eq_one i] at hdiv
  exact hp.ne_one (Nat.dvd_one.mp hdiv)

/-- The finite set of primes dividing at least one side on a given axis. -/
def axisPrimeDivisors {d : ℕ} (palette : Finset (Box d)) (i : Fin d) : Finset ℕ :=
  palette.biUnion (fun R => (R i : ℕ).primeFactors)

theorem mem_axisPrimeDivisors {d : ℕ} (palette : Finset (Box d)) (i : Fin d) (p : ℕ) :
    p ∈ axisPrimeDivisors palette i ↔ Nat.Prime p ∧ ∃ R ∈ palette, p ∣ (R i : ℕ) := by
  simp only [axisPrimeDivisors, Finset.mem_biUnion, Nat.mem_primeFactors]
  constructor
  · rintro ⟨R, hR, hp, hdiv, _⟩
    exact ⟨hp, R, hR, hdiv⟩
  · rintro ⟨hp, R, hR, hdiv⟩
    exact ⟨R, hR, hp, hdiv, Nat.ne_of_gt (R i).property⟩

/-- A finite version of the pair-of-axes test, using only side-length primes. -/
def FiniteTwoAxisCondition {d : ℕ} (palette : Finset (Box d)) : Prop :=
  ∀ (i j : Fin d), i ≠ j →
    ∀ p ∈ axisPrimeDivisors palette i, ∀ q ∈ axisPrimeDivisors palette j,
      ∃ R ∈ palette, ¬ p ∣ (R i : ℕ) ∧ ¬ q ∣ (R j : ℕ)

theorem TwoAxisCondition.finite {d : ℕ} {palette : Finset (Box d)}
    (hP : TwoAxisCondition palette) : FiniteTwoAxisCondition palette := by
  intro i j hij p hp q hq
  exact hP i j hij p q ((mem_axisPrimeDivisors palette i p).mp hp).1
    ((mem_axisPrimeDivisors palette j q).mp hq).1

theorem VolumeGCDOne.twoAxisCondition_iff_finite {d : ℕ} {palette : Finset (Box d)}
    (hV : VolumeGCDOne palette) :
    TwoAxisCondition palette ↔ FiniteTwoAxisCondition palette := by
  constructor
  · exact TwoAxisCondition.finite
  · intro hfinite i j hij p q hp hq
    by_cases hpi : p ∈ axisPrimeDivisors palette i
    · by_cases hqj : q ∈ axisPrimeDivisors palette j
      · exact hfinite i j hij p hpi q hqj
      · obtain ⟨R, hR, hRp⟩ := hV.exists_axis_not_dvd i hp
        refine ⟨R, hR, hRp, ?_⟩
        intro hRq
        exact hqj ((mem_axisPrimeDivisors palette j q).mpr ⟨hq, R, hR, hRq⟩)
    · obtain ⟨R, hR, hRq⟩ := hV.exists_axis_not_dvd j hq
      refine ⟨R, hR, ?_, hRq⟩
      intro hRp
      exact hpi ((mem_axisPrimeDivisors palette i p).mpr ⟨hp, R, hR, hRp⟩)

instance finiteTwoAxisConditionDecidable {d : ℕ} (palette : Finset (Box d)) :
    Decidable (FiniteTwoAxisCondition palette) := by
  unfold FiniteTwoAxisCondition
  infer_instance

end ContinuousRectangleTilings
