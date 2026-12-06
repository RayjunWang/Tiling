import Theorems.RectangleTilingsMacroWeights
import Theorems.RectangleTilingsArithmetic

set_option autoImplicit false

namespace ContinuousRectangleTilings

open scoped BigOperators

/-- A finite family of lengths of gcd one generates every sufficiently
large natural number by nonnegative addition. -/
theorem eventually_sum_of_lengths {ι : Type*} (s : Finset ι) (f : ι → ℕ)
    (h : s.gcd f = 1) :
    ∃ cutoff : ℕ, ∀ n ≥ cutoff, ∃ coeff : ι → ℕ, (∑ i ∈ s, coeff i * f i) = n := by
  obtain ⟨c, hc⟩ := finset_nat_gcd_bezout s f
  rw [h, Nat.cast_one] at hc
  let p (i : ι) := (c i).toNat
  let m (i : ι) := (-c i).toNat
  let A := ∑ i ∈ s, p i * f i
  let B := ∑ i ∈ s, m i * f i
  have hsplit (i : ι) : (p i : ℤ) - (m i : ℤ) = c i := by
    dsimp [p, m]
    omega
  have hab : (A : ℤ) - (B : ℤ) = 1 := by
    dsimp only [A, B]
    push_cast
    rw [← Finset.sum_sub_distrib]
    calc
      _ = ∑ i ∈ s, c i * (f i : ℤ) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← sub_mul, hsplit i]
      _ = 1 := hc
  have hA : A = B + 1 := by omega
  refine ⟨B * B, ?_⟩
  intro n hn
  by_cases hB : B = 0
  · refine ⟨fun i => n * p i, ?_⟩
    have hA' : A = 1 := by omega
    simp only [mul_assoc, ← Finset.mul_sum, ← show A = (∑ i ∈ s, p i * f i) from rfl,
      hA', mul_one]
  · have hp : 0 < B := Nat.pos_of_ne_zero hB
    let q := n / B
    let r := n % B
    have hq : B ≤ q := (Nat.le_div_iff_mul_le hp).mpr hn
    have hr : r < B := Nat.mod_lt _ hp
    have hqr : q - r + r = q := Nat.sub_add_cancel (hr.le.trans hq)
    refine ⟨fun i => (q - r) * m i + r * p i, ?_⟩
    calc
      _ = (q - r) * B + r * A := by
        simp only [A, B, add_mul, mul_assoc, Finset.mul_sum, Finset.sum_add_distrib]
      _ = n := by
        rw [hA, Nat.mul_add, Nat.mul_one, ← Nat.add_assoc, ← Nat.add_mul, hqr, Nat.mul_comm q B]
        exact Nat.div_add_mod n B

/-- Uniformly large normal widths can be filled by bands of original tile
widths on every coordinate axis. -/
theorem VolumeGCDOne.eventually_sum_of_axis_lengths {d : ℕ} {P : Finset (Box d)}
    (hV : VolumeGCDOne P) :
    ∃ cutoff : ℕ, ∀ (i : Fin d) (n : ℕ), cutoff ≤ n →
      ∃ c : Box d → ℕ, (∑ R ∈ P, c R * (R i : ℕ)) = n := by
  classical
  have h (i : Fin d) := eventually_sum_of_lengths P (fun R => (R i : ℕ))
    (hV.axis_gcd_eq_one i)
  let threshold (i : Fin d) := (h i).choose
  refine ⟨Finset.univ.sup threshold, ?_⟩
  intro i n hn
  exact (h i).choose_spec n ((Finset.le_sup (f := threshold) (Finset.mem_univ i)).trans hn)

end ContinuousRectangleTilings
