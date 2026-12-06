import Definitions.Def_ContinuousRectangleTilings20261201
import Mathlib.Data.Int.Basic
import Mathlib.Data.Int.ModEq
import Mathlib.Data.Nat.Find
import Mathlib.Tactic

/-!
# The q-adic parity configuration

The arithmetic construction used for a compact free orbit closure. The base
`q` need not be prime. The depth of a nonzero lattice point is the first
positive exponent for which it leaves the coordinatewise divisibility kernel.
-/

set_option autoImplicit false

namespace ContinuousRectangleTilings

def AdicDivisible {d : ℕ} (q k : ℕ) (u : Site d) : Prop :=
  ∀ i, ((q ^ k : ℕ) : ℤ) ∣ u i

instance adicDivisibleDecidable {d : ℕ} (q k : ℕ) (u : Site d) :
    Decidable (AdicDivisible q k u) := by
  unfold AdicDivisible
  infer_instance

theorem adicDivisible_zero {d : ℕ} (q k : ℕ) : AdicDivisible q k (0 : Site d) :=
  fun _ => dvd_zero _

theorem adicDivisible_exponent_zero {d : ℕ} (q : ℕ) (u : Site d) :
    AdicDivisible q 0 u := by
  intro i
  simp

theorem AdicDivisible.mono {d q k l : ℕ} {u : Site d}
    (hu : AdicDivisible q k u) (hlk : l ≤ k) : AdicDivisible q l u := by
  intro i
  exact (Int.natCast_dvd_natCast.mpr (pow_dvd_pow q hlk)).trans (hu i)

theorem AdicDivisible.add {d q k : ℕ} {u v : Site d}
    (hu : AdicDivisible q k u) (hv : AdicDivisible q k v) :
    AdicDivisible q k (u + v) := fun i => dvd_add (hu i) (hv i)

theorem AdicDivisible.sub {d q k : ℕ} {u v : Site d}
    (hu : AdicDivisible q k u) (hv : AdicDivisible q k v) :
    AdicDivisible q k (u - v) := fun i => dvd_sub (hu i) (hv i)

@[simp] theorem adicDivisible_neg_iff {d : ℕ} (q k : ℕ) (u : Site d) :
    AdicDivisible q k (-u) ↔ AdicDivisible q k u := by
  simp only [AdicDivisible, Pi.neg_apply, dvd_neg]

theorem adicDivisible_add_iff {d q k : ℕ} {u v : Site d}
    (hv : AdicDivisible q k v) :
    AdicDivisible q k (u + v) ↔ AdicDivisible q k u := by
  constructor
  · intro h
    have hs := h.sub hv
    simpa only [add_sub_cancel_right] using hs
  · exact fun h => h.add hv

theorem exists_adic_exit {d : ℕ} (q : ℕ) (hq : 2 ≤ q) {u : Site d} (hu : u ≠ 0) :
    ∃ k : ℕ, ¬ AdicDivisible q k u := by
  classical
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hu
  have hi0 : u i ≠ 0 := hi
  refine ⟨(u i).natAbs + 1, ?_⟩
  intro h
  have hd : q ^ ((u i).natAbs + 1) ∣ (u i).natAbs :=
    Int.natCast_dvd.mp (h i)
  have hle : q ^ ((u i).natAbs + 1) ≤ (u i).natAbs :=
    Nat.le_of_dvd (Int.natAbs_pos.mpr hi0) hd
  have hlt : (u i).natAbs < q ^ ((u i).natAbs + 1) := by
    exact lt_trans (Nat.lt_succ_self _) (Nat.lt_pow_self (by omega : 1 < q))
  exact (not_le_of_gt hlt) hle

noncomputable def adicDepth {d : ℕ} (q : ℕ) (hq : 2 ≤ q) (u : Site d) : ℕ :=
  if hu : u = 0 then 0 else Nat.find (exists_adic_exit q hq hu)

@[simp] theorem adicDepth_zero {d : ℕ} (q : ℕ) (hq : 2 ≤ q) :
    adicDepth q hq (0 : Site d) = 0 := by simp [adicDepth]

theorem adicDepth_exit {d : ℕ} (q : ℕ) (hq : 2 ≤ q) {u : Site d} (hu : u ≠ 0) :
    ¬ AdicDivisible q (adicDepth q hq u) u := by
  simpa only [adicDepth, dif_neg hu] using Nat.find_spec (exists_adic_exit q hq hu)

theorem adicDepth_divisible_before {d : ℕ} (q : ℕ) (hq : 2 ≤ q)
    {u : Site d} {k : ℕ} (hk : k < adicDepth q hq u) : AdicDivisible q k u := by
  classical
  by_cases hu : u = 0
  · subst u
    exact adicDivisible_zero q k
  · have hlt : k < Nat.find (exists_adic_exit q hq hu) := by
      simpa only [adicDepth, dif_neg hu] using hk
    exact not_not.mp (Nat.find_min (exists_adic_exit q hq hu) hlt)

theorem adicDepth_eq_of_first_exit {d : ℕ} (q : ℕ) (hq : 2 ≤ q)
    {u : Site d} {k : ℕ} (hexit : ¬ AdicDivisible q k u)
    (hbefore : ∀ l < k, AdicDivisible q l u) : adicDepth q hq u = k := by
  have hu : u ≠ 0 := by
    rintro rfl
    exact hexit (adicDivisible_zero q k)
  rw [adicDepth, dif_neg hu]
  apply (Nat.find_eq_iff _).mpr
  exact ⟨hexit, fun l hl => not_not.mpr (hbefore l hl)⟩

theorem adicDepth_le_of_exit {d : ℕ} (q : ℕ) (hq : 2 ≤ q)
    {u : Site d} {k : ℕ} (hexit : ¬ AdicDivisible q k u) : adicDepth q hq u ≤ k := by
  have hu : u ≠ 0 := by
    rintro rfl
    exact hexit (adicDivisible_zero q k)
  simpa only [adicDepth, dif_neg hu] using Nat.find_min' (exists_adic_exit q hq hu) hexit

theorem adicDepth_pos {d : ℕ} (q : ℕ) (hq : 2 ≤ q) {u : Site d} (hu : u ≠ 0) :
    0 < adicDepth q hq u := by
  have h := adicDepth_exit q hq hu
  by_contra hnot
  have heq : adicDepth q hq u = 0 := by omega
  rw [heq] at h
  exact h (adicDivisible_exponent_zero q u)

/-- Outside the `q^k` kernel, translation by a member of that kernel preserves
the entire first-exit depth, and therefore preserves its parity. -/
theorem adicDepth_add_of_divisible {d : ℕ} (q : ℕ) (hq : 2 ≤ q)
    {u v : Site d} {k : ℕ} (hu : ¬ AdicDivisible q k u)
    (hv : AdicDivisible q k v) : adicDepth q hq (u + v) = adicDepth q hq u := by
  have hu0 : u ≠ 0 := by rintro rfl; exact hu (adicDivisible_zero q k)
  have hle := adicDepth_le_of_exit q hq hu
  apply adicDepth_eq_of_first_exit q hq
  · intro h
    exact adicDepth_exit q hq hu0 ((adicDivisible_add_iff (hv.mono hle)).mp h)
  · intro l hl
    exact (adicDepth_divisible_before q hq hl).add (hv.mono (Nat.le_trans hl.le hle))

theorem adicDepth_sub_of_divisible {d : ℕ} (q : ℕ) (hq : 2 ≤ q)
    {u v : Site d} {k : ℕ} (hu : ¬ AdicDivisible q k u)
    (hv : AdicDivisible q k v) : adicDepth q hq (u - v) = adicDepth q hq u := by
  simpa only [sub_eq_add_neg] using
    adicDepth_add_of_divisible q hq hu ((adicDivisible_neg_iff q k v).mpr hv)

@[simp] theorem adicDepth_neg {d : ℕ} (q : ℕ) (hq : 2 ≤ q) (u : Site d) :
    adicDepth q hq (-u) = adicDepth q hq u := by
  by_cases hu : u = 0
  · subst u
    simp
  · apply adicDepth_eq_of_first_exit q hq
    · simpa only [adicDivisible_neg_iff] using adicDepth_exit q hq hu
    · intro l hl
      exact (adicDivisible_neg_iff q l u).mpr (adicDepth_divisible_before q hq hl)

def adicParity (k : ℕ) : Bool := decide (k % 2 = 1)

theorem adicParity_succ_ne (k : ℕ) : adicParity (k + 1) ≠ adicParity k := by
  have hlt : k % 2 < 2 := Nat.mod_lt _ (by decide)
  have hcases : k % 2 = 0 ∨ k % 2 = 1 := by omega
  rcases hcases with h | h <;> simp [adicParity, Nat.add_mod, h]

noncomputable def adicConfiguration {d : ℕ} (q : ℕ) (hq : 2 ≤ q) : Site d → Bool :=
  fun u => adicParity (adicDepth q hq u)

@[simp] theorem adicConfiguration_zero {d : ℕ} (q : ℕ) (hq : 2 ≤ q) :
    adicConfiguration q hq (0 : Site d) = false := by simp [adicConfiguration, adicParity]

theorem adicConfiguration_add_of_divisible {d : ℕ} (q : ℕ) (hq : 2 ≤ q)
    {u v : Site d} {k : ℕ} (hu : ¬ AdicDivisible q k u)
    (hv : AdicDivisible q k v) : adicConfiguration q hq (u + v) = adicConfiguration q hq u := by
  simp only [adicConfiguration, adicDepth_add_of_divisible q hq hu hv]

theorem adicConfiguration_sub_of_divisible {d : ℕ} (q : ℕ) (hq : 2 ≤ q)
    {u v : Site d} {k : ℕ} (hu : ¬ AdicDivisible q k u)
    (hv : AdicDivisible q k v) : adicConfiguration q hq (u - v) = adicConfiguration q hq u := by
  simp only [adicConfiguration, adicDepth_sub_of_divisible q hq hu hv]

/-- A point having one coordinate exactly `q^k` and all others zero. -/
def adicPoint {d : ℕ} (q k : ℕ) (i : Fin d) : Site d :=
  Pi.single i ((q ^ k : ℕ) : ℤ)

theorem adicDivisible_point {d : ℕ} (q k : ℕ) (i : Fin d) :
    AdicDivisible q k (adicPoint q k i) := by
  intro j
  by_cases hj : j = i
  · subst j
    simp [adicPoint]
  · simp [adicPoint, hj]

theorem not_adicDivisible_point_succ {d : ℕ} (q : ℕ) (hq : 2 ≤ q)
    (k : ℕ) (i : Fin d) : ¬ AdicDivisible q (k + 1) (adicPoint q k i) := by
  intro h
  have hcast : ((q ^ (k + 1) : ℕ) : ℤ) ∣ ((q ^ k : ℕ) : ℤ) := by
    simpa only [adicPoint, Pi.single_eq_same] using h i
  have hdiv : q ^ (k + 1) ∣ q ^ k := Int.natCast_dvd_natCast.mp hcast
  have hpos : 0 < q ^ k := pow_pos (by omega : 0 < q) k
  have hle : q ^ (k + 1) ≤ q ^ k := Nat.le_of_dvd hpos hdiv
  have hlt : q ^ k < q ^ (k + 1) := Nat.pow_lt_pow_right (by omega : 1 < q) (by omega)
  exact (not_le_of_gt hlt) hle

theorem adicDepth_point {d : ℕ} (q : ℕ) (hq : 2 ≤ q) (k : ℕ) (i : Fin d) :
    adicDepth q hq (adicPoint q k i) = k + 1 := by
  apply adicDepth_eq_of_first_exit q hq (not_adicDivisible_point_succ q hq k i)
  intro l hl
  exact (adicDivisible_point q k i).mono (by omega)

/-- A residue class one level deeper than a nonzero shift distinguishes its
parity from the parity after subtracting that shift. -/
theorem adicConfiguration_sub_ne_of_congruent_point {d : ℕ}
    (q : ℕ) (hq : 2 ≤ q) {g u : Site d} (hg : g ≠ 0) (i : Fin d)
    (hcong : AdicDivisible q (adicDepth q hq g + 1)
      (u - adicPoint q (adicDepth q hq g) i)) :
    adicConfiguration q hq (u - g) ≠ adicConfiguration q hq u := by
  let r := adicDepth q hq g
  let a := adicPoint q r i
  have ha : ¬ AdicDivisible q (r + 1) a := not_adicDivisible_point_succ q hq r i
  have hcong' : AdicDivisible q (r + 1) (u - a) := hcong
  have hdepth_u : adicDepth q hq u = r + 1 := by
    have h := adicDepth_add_of_divisible q hq ha hcong'
    have heq : a + (u - a) = u := by abel
    rw [heq] at h
    exact h.trans (adicDepth_point q hq r i)
  have hu : AdicDivisible q r u := by
    have h := (hcong'.mono (Nat.le_succ r)).add (adicDivisible_point q r i)
    change AdicDivisible q r ((u - a) + a) at h
    have heq : (u - a) + a = u := by abel
    simpa only [heq] using h
  have hgneg : ¬ AdicDivisible q r (-g) := by
    simpa only [adicDivisible_neg_iff] using adicDepth_exit q hq hg
  have hdepth_sub : adicDepth q hq (u - g) = r := by
    calc
      adicDepth q hq (u - g) = adicDepth q hq (-g + u) := by congr 1; abel
      _ = adicDepth q hq (-g) := adicDepth_add_of_divisible q hq hgneg hu
      _ = r := adicDepth_neg q hq g
  change adicParity (adicDepth q hq (u - g)) ≠ adicParity (adicDepth q hq u)
  rw [hdepth_sub, hdepth_u]
  exact (adicParity_succ_ne r).symm

/-- One finite cube contains representatives of every coordinatewise residue
class modulo any positive integer. -/
theorem exists_finite_residue_representatives (d m : ℕ) (hm : 0 < m) :
    ∃ W : Finset (Site d), ∀ z : Site d, ∃ w ∈ W, ∀ i,
      (m : ℤ) ∣ w i - z i := by
  classical
  let embed : (Fin d → Fin m) → Site d := fun w i => ((w i).val : ℤ)
  refine ⟨Finset.univ.image embed, ?_⟩
  intro z
  have hres (i : Fin d) : ∃ n : ℕ, (n : ℤ) < (m : ℤ) ∧
      Int.ModEq (m : ℤ) (n : ℤ) (z i) :=
    Int.existsUnique_equiv_nat (z i) (by exact_mod_cast hm)
  choose n hn hmod using hres
  let w : Fin d → Fin m := fun i => ⟨n i, by exact_mod_cast hn i⟩
  refine ⟨embed w, Finset.mem_image.mpr ⟨w, Finset.mem_univ w, rfl⟩, ?_⟩
  intro i
  exact Int.modEq_iff_dvd.mp (hmod i).symm

/-- Every nonzero shift is separated from every translate of the q-adic
configuration by a common finite set of coordinates. -/
theorem adicConfiguration_finite_separation {d : ℕ} (q : ℕ) (hq : 2 ≤ q) :
    ∀ g : Site d, g ≠ 0 → ∃ W : Finset (Site d), ∀ t : Site d,
      ∃ w ∈ W, shift t (adicConfiguration q hq) (w - g) ≠
        shift t (adicConfiguration q hq) w := by
  intro g hg
  obtain ⟨i, _⟩ := Function.ne_iff.mp hg
  let r := adicDepth q hq g
  let a := adicPoint q r i
  let m := q ^ (r + 1)
  obtain ⟨W, hW⟩ := exists_finite_residue_representatives d m
    (pow_pos (by omega : 0 < q) _)
  refine ⟨W, ?_⟩
  intro t
  obtain ⟨w, hw, hwres⟩ := hW (t + a)
  have hcong : AdicDivisible q (r + 1) ((w - t) - a) := by
    intro j
    simpa only [m, Pi.add_apply, Pi.sub_apply, sub_sub] using hwres j
  have hdiff := adicConfiguration_sub_ne_of_congruent_point q hq hg i hcong
  refine ⟨w, hw, ?_⟩
  change adicConfiguration q hq ((w - g) - t) ≠ adicConfiguration q hq (w - t)
  have heq : (w - g) - t = (w - t) - g := by abel
  rw [heq]
  exact hdiff

end ContinuousRectangleTilings
