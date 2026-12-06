import Theorems.RectangleTilingsBarGrowth
import Theorems.RectangleTilingsCyclicReduction

/-!
# Periodic rows and powers of the bar cocycle

Only the labels on the horizontal axis must be periodic. The complete tiling
need not be periodic in either direction.
-/

set_option autoImplicit false

namespace ContinuousRectangleTilings

namespace FlatGridEdges

variable {G : Type*} [Group G]

/-- Agreement on the horizontal-axis edges gives agreement of potentials
on that axis, including negative coordinates. -/
theorem potential_eq_of_horizontal_zero_eq (E F : FlatGridEdges G)
    (hrow : ∀ i : ℤ, E.horizontal i 0 = F.horizontal i 0) (i : ℤ) :
    E.potential i 0 = F.potential i 0 := by
  induction i using Int.induction_on with
  | zero => simp
  | succ n ih => rw [potential_step_horizontal, potential_step_horizontal, ih, hrow]
  | pred n ih =>
    apply mul_right_cancel (b := E.horizontal (-(n : ℤ) - 1) 0)
    rw [← potential_step_horizontal, hrow, ← potential_step_horizontal,
      show -(n : ℤ) - 1 + 1 = -(n : ℤ) by omega]
    exact ih

end FlatGridEdges

namespace BarCocycle

open BarFreeProduct

/-- Exact periodicity of the type-and-offset labels on the horizontal axis. -/
def RowPeriodic {p q : ℕ+} (x : TilingSpace (palette p q)) (m : ℤ) : Prop :=
  ∀ i : ℤ, x.val (![i + m, 0] : Site 2) = x.val (![i, 0] : Site 2)

theorem barPotential_eq_of_row_eq {p q : ℕ+} (x y : TilingSpace (palette p q))
    (hrow : ∀ i : ℤ, x.val (![i, 0] : Site 2) = y.val (![i, 0] : Site 2)) (i : ℤ) :
    (barGridEdges x).potential i 0 = (barGridEdges y).potential i 0 := by
  apply FlatGridEdges.potential_eq_of_horizontal_zero_eq
  intro j
  change horizontalEdge (horizontalGenerator : BarFreeProduct (p : ℕ) (q : ℕ))
    verticalGenerator x.val (![j, 0] : Site 2) =
    horizontalEdge (horizontalGenerator : BarFreeProduct (p : ℕ) (q : ℕ))
      verticalGenerator y.val (![j, 0] : Site 2)
  simp only [horizontalEdge, hrow j]

/-- The group cocycle identity along a periodic row. -/
theorem barPotential_add_of_row_periodic {p q : ℕ+} (x : TilingSpace (palette p q))
    (m : ℤ) (hperiod : RowPeriodic x m) (i : ℤ) :
    (barGridEdges x).potential (m + i) 0 =
      (barGridEdges x).potential m 0 * (barGridEdges x).potential i 0 := by
  have hrow : ∀ j : ℤ,
      (shiftTiling (-(![m, 0] : Site 2)) x).val (![j, 0] : Site 2) =
        x.val (![j, 0] : Site 2) := by
    intro j
    change x.val ((![j, 0] : Site 2) - -(![m, 0] : Site 2)) = _
    rw [sub_neg_eq_add]
    have hs : (![j, 0] : Site 2) + (![m, 0] : Site 2) = (![j + m, 0] : Site 2) := by
      funext k
      fin_cases k <;> simp
    rw [hs]
    exact hperiod j
  have h := barPotential_add x m 0 i 0
  rw [barPotential_eq_of_row_eq _ _ hrow] at h
  simpa only [add_zero] using h

/-- Repeating a row period repeats the actual holonomy multiplicatively. -/
theorem barPotential_period_mul {p q : ℕ+} (x : TilingSpace (palette p q))
    (m : ℕ) (hperiod : RowPeriodic x (m : ℤ)) (n : ℕ) :
    (barGridEdges x).potential ((m * n : ℕ) : ℤ) 0 =
      ((barGridEdges x).potential (m : ℤ) 0) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h := barPotential_add_of_row_periodic x (m : ℤ) hperiod ((m * n : ℕ) : ℤ)
    rw [ih] at h
    simpa only [Nat.mul_succ, Nat.cast_add, add_comm (m : ℤ), pow_succ'] using h

/-- An exact period-root relation transfers the horizontal slope-two bound
to every power of the root. Division by the period leaves a bounded remainder. -/
theorem periodic_row_root_length_le {p q : ℕ+} (x : TilingSpace (palette p q))
    (m : ℕ) (hm : 0 < m) (hperiod : RowPeriodic x (m : ℤ))
    (a g : BarFreeProduct (p : ℕ) (q : ℕ))
    (hroot : (barGridEdges x).potential (m : ℤ) 0 = a * g ^ m * a⁻¹) (n : ℕ) :
    syllableLength (g ^ n) ≤
      2 * n + (2 + 2 * syllableLength a + m * syllableLength g) := by
  have hlarge (k : ℕ) : syllableLength (g ^ (m * k)) ≤ 2 * (m * k) + 2 + 2 * syllableLength a := by
    have hpow : ((barGridEdges x).potential (m : ℤ) 0) ^ k = a * g ^ (m * k) * a⁻¹ := by
      rw [hroot, conj_pow, ← pow_mul]
    have hupper : syllableLength (((barGridEdges x).potential (m : ℤ) 0) ^ k) ≤ 2 * (m * k) + 2 := by
      rw [← barPotential_period_mul x m hperiod k]
      exact horizontal_barPotential_length_le x (m * k)
    have hlower := syllableLength_le_conjugate a (g ^ (m * k))
    rw [← hpow] at hlower
    omega
  have hdecomp : m * (n / m) + n % m = n := Nat.div_add_mod n m
  have hmod : n % m < m := Nat.mod_lt n hm
  have hremainder : syllableLength (g ^ (n % m)) ≤ m * syllableLength g := by
    have h := ReducedWords.length_pow_le _ _ g (n % m)
    exact le_trans h (Nat.mul_le_mul_right _ (Nat.le_of_lt hmod))
  have htri := syllableLength_mul (g ^ (m * (n / m))) (g ^ (n % m))
  rw [← pow_add, hdecomp] at htri
  have hblock := hlarge (n / m)
  omega

private theorem multiplicative_zmod_pow_of_modEq_one {q m : ℕ}
    (hm : Nat.ModEq q m 1) (b : Multiplicative (ZMod q)) : b ^ m = b := by
  have hc : (m : ZMod q) = 1 := by
    simpa only [Nat.cast_one] using (ZMod.natCast_eq_natCast_iff m 1 q).2 hm
  change Multiplicative.ofAdd b.toAdd ^ m = Multiplicative.ofAdd b.toAdd
  rw [← ofAdd_nsmul]
  congr 1
  simp [nsmul_eq_mul, hc]

/-- A row period congruent to one modulo the vertical bar length forces
the root's vertical residue to vanish. -/
theorem vertical_residue_periodic_row_root {p q : ℕ+} (x : TilingSpace (palette p q))
    (m : ℕ) (hmq : Nat.ModEq (q : ℕ) m 1)
    (a g : BarFreeProduct (p : ℕ) (q : ℕ))
    (hroot : (barGridEdges x).potential (m : ℤ) 0 = a * g ^ m * a⁻¹) :
    (residues g).2 = 1 := by
  have h := congrArg (ReducedWords.rightProjection (Multiplicative (ZMod (p : ℕ)))
    (Multiplicative (ZMod (q : ℕ)))) hroot
  rw [ReducedWords.rightProjection_conjugate, map_pow,
    multiplicative_zmod_pow_of_modEq_one hmq] at h
  simp only [ReducedWords.rightProjection_eq_snd_toProd] at h
  have hzero : (residues ((barGridEdges x).potential (m : ℤ) 0)).2 = 1 := by
    rw [residues_barPotential]
    simp
  change (residues ((barGridEdges x).potential (m : ℤ) 0)).2 = _ at h
  exact h.symm.trans hzero

/-- The period-root relation in a periodic bar row cannot have an
infinite-order root: its horizontal bar-length power already equals one. -/
theorem periodic_row_root_horizontal_power_eq_one {p q : ℕ+}
    (x : TilingSpace (palette p q)) (m : ℕ) (hm : 0 < m)
    (hperiod : RowPeriodic x (m : ℤ)) (hmq : Nat.ModEq (q : ℕ) m 1)
    (a g : BarFreeProduct (p : ℕ) (q : ℕ))
    (hroot : (barGridEdges x).potential (m : ℤ) 0 = a * g ^ m * a⁻¹) :
    g ^ (p : ℕ) = 1 := by
  apply horizontal_power_eq_one_of_power_bound g
    (vertical_residue_periodic_row_root x m hmq a g hroot)
    (2 + 2 * syllableLength a + m * syllableLength g)
  exact periodic_row_root_length_le x m hm hperiod a g hroot

end BarCocycle

end ContinuousRectangleTilings
