import Theorems.RectangleTilingsSemigroup
import Mathlib.Data.Nat.Factorization.LCM

/-!
# Divisibility for the large-box strip construction

Normalize a finite length family by its gcd to obtain eventual positive
sums. A prime-power obstruction to a strip width is detected in at least
one original side of its least common multiple.
-/

set_option autoImplicit false

namespace ContinuousRectangleTilings

open scoped BigOperators

theorem eventually_sum_of_lengths_dvd_gcd {ι : Type*} (s : Finset ι) (f : ι → ℕ) :
    ∃ cutoff : ℕ, ∀ n ≥ cutoff, s.gcd f ∣ n →
      ∃ coeff : ι → ℕ, (∑ i ∈ s, coeff i * f i) = n := by
  let g := s.gcd f
  by_cases hzero : g = 0
  · refine ⟨0, fun n _ hdiv => ⟨fun _ => 0, ?_⟩⟩
    change g ∣ n at hdiv
    rw [hzero, Nat.zero_dvd] at hdiv
    simp [hdiv]
  · have hg : 0 < g := Nat.pos_of_ne_zero hzero
    let reduced (i : ι) := f i / g
    have hscaled (i : ι) (hi : i ∈ s) : g * reduced i = f i :=
      Nat.mul_div_cancel' (Finset.gcd_dvd hi)
    have hgcd : s.gcd reduced = 1 := by
      have he : (s.gcd fun i => g * reduced i) = g := Finset.gcd_congr rfl hscaled
      rw [Finset.gcd_mul_left] at he
      have he' : g * s.gcd reduced = g * 1 := by simpa using he
      exact Nat.eq_of_mul_eq_mul_left hg he'
    obtain ⟨cutoff, hsum⟩ := eventually_sum_of_lengths s reduced hgcd
    refine ⟨g * cutoff, fun n hn hdiv => ?_⟩
    change g ∣ n at hdiv
    obtain ⟨k, rfl⟩ := hdiv
    have hk : cutoff ≤ k := Nat.le_of_mul_le_mul_left hn hg
    obtain ⟨coeff, hc⟩ := hsum k hk
    refine ⟨coeff, ?_⟩
    calc
      _ = g * ∑ i ∈ s, coeff i * reduced i := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i hi => ?_
        rw [← hscaled i hi]
        ring
      _ = g * k := by rw [hc]

/-- Least common multiples preserve whether some length has a given
prime-power divisor. -/
theorem exists_dvd_of_prime_pow_dvd_finset_lcm {ι : Type*} (s : Finset ι) (f : ι → ℕ)
    (hpos : ∀ i ∈ s, 0 < f i) {p k : ℕ} (hp : Nat.Prime p) (hk : 0 < k)
    (hd : p ^ k ∣ s.lcm f) : ∃ i ∈ s, p ^ k ∣ f i := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have he : p ^ k = 1 := Nat.dvd_one.mp (by simpa using hd)
    exact (hp.ne_one ((Nat.pow_eq_one.mp he).resolve_right hk.ne')).elim
  | @insert i s his ih =>
    have hi : f i ≠ 0 := (hpos i (Finset.mem_insert_self _ _)).ne'
    have hs : ∀ j ∈ s, 0 < f j := fun j hj => hpos j (Finset.mem_insert_of_mem hj)
    have hn : s.lcm f ≠ 0 := fun h => by
      obtain ⟨j, hj, h0⟩ := Finset.lcm_eq_zero_iff.mp h
      exact (hs j hj).ne' h0
    have hlu : Nat.lcm (f i) (s.lcm f) ≠ 0 := Nat.lcm_ne_zero hi hn
    have hle := (hp.pow_dvd_iff_le_factorization hlu).mp (by simpa [Finset.lcm_insert] using hd)
    rw [Nat.factorization_lcm hi hn, Finsupp.sup_apply] at hle
    change k ≤ max ((f i).factorization p) ((s.lcm f).factorization p) at hle
    rcases le_max_iff.mp hle with h | h
    · exact ⟨i, Finset.mem_insert_self _ _, (hp.pow_dvd_iff_le_factorization hi).mpr h⟩
    · obtain ⟨j, hj, hdj⟩ := ih hs ((hp.pow_dvd_iff_le_factorization hn).mpr h)
      exact ⟨j, Finset.mem_insert_of_mem hj, hdj⟩

end ContinuousRectangleTilings

