import Theorems.RectangleTilingsArithmetic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Int.GCD
import Mathlib.Tactic.Ring

/-!
# Scale-independent coefficients for the macro alphabet

Each side of an original box is multiplied independently by `a` or `b`.
The two coefficients 2 and -1 implement `2*a-b=1`. Taking their products
gives coefficients for all variants, independent of the scale. Integer
Bezout coefficients for the original volumes then give total weight one.
This is the arithmetic identity in Section 3 of the archived global D4
construction; the identity itself holds in every dimension.
-/

set_option autoImplicit false

namespace ContinuousRectangleTilings

open scoped BigOperators

/-- Integer Bezout coefficients for the gcd of a finite list of naturals. -/
theorem finset_nat_gcd_bezout {ι : Type*} (s : Finset ι) (f : ι → ℕ) :
    ∃ c : ι → ℤ, ∑ i ∈ s, c i * (f i : ℤ) = ((s.gcd f : ℕ) : ℤ) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨fun _ => 0, by simp⟩
  | @insert a s ha ih =>
      obtain ⟨c, hc⟩ := ih
      let A := Nat.gcdA (f a) (s.gcd f)
      let B := Nat.gcdB (f a) (s.gcd f)
      refine ⟨fun i => if i = a then A else B * c i, ?_⟩
      rw [Finset.sum_insert ha]
      simp only [ite_true]
      have hsum : (∑ i ∈ s, (if i = a then A else B * c i) * (f i : ℤ)) =
          B * ∑ i ∈ s, c i * (f i : ℤ) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i hi
        rw [if_neg (ne_of_mem_of_not_mem hi ha)]
        ring
      rw [hsum, hc, Finset.gcd_insert]
      have hab := Nat.gcd_eq_gcd_ab (f a) (s.gcd f)
      change A * (f a : ℤ) + B * ((s.gcd f : ℕ) : ℤ) =
        (Nat.gcd (f a) (s.gcd f) : ℤ)
      dsimp [A, B]
      rw [hab]
      ring

theorem VolumeGCDOne.exists_integer_volume_weights {d : ℕ}
    {palette : Finset (Box d)} (hV : VolumeGCDOne palette) :
    ∃ c : Box d → ℤ, ∑ R ∈ palette, c R * (volume R : ℤ) = 1 := by
  obtain ⟨c, hc⟩ := finset_nat_gcd_bezout palette volume
  refine ⟨c, ?_⟩
  simpa only [show palette.gcd volume = 1 from hV, Nat.cast_one] using hc

/-- `false` selects the a-side; `true` selects the b-side. -/
abbrev MacroVariant (d : ℕ) := Fin d → Bool

def macroSideScale (a b : ℕ+) (e : Bool) : ℕ+ := if e then b else a

def expandedBox {d : ℕ} (a b : ℕ+) (R : Box d) (e : MacroVariant d) : Box d :=
  fun i => macroSideScale a b (e i) * R i

/-- A product of 2 for every a-side and -1 for every b-side. -/
def macroVariantWeight {d : ℕ} (e : MacroVariant d) : ℤ :=
  ∏ i : Fin d, if e i then (-1 : ℤ) else 2

def macroASideCount {d : ℕ} (e : MacroVariant d) : ℕ :=
  (Finset.univ.filter (fun i => e i = false)).card

def macroBSideCount {d : ℕ} (e : MacroVariant d) : ℕ :=
  (Finset.univ.filter (fun i => e i = true)).card

theorem macroVariantWeight_eq_powers {d : ℕ} (e : MacroVariant d) :
    macroVariantWeight e = (2 : ℤ) ^ macroASideCount e * (-1 : ℤ) ^ macroBSideCount e := by
  classical
  unfold macroVariantWeight
  rw [Finset.prod_ite]
  simp [macroASideCount, macroBSideCount, mul_comm]

theorem volume_expandedBox {d : ℕ} (a b : ℕ+) (R : Box d) (e : MacroVariant d) :
    (volume (expandedBox a b R e) : ℤ) =
      (volume R : ℤ) * ∏ i : Fin d, (macroSideScale a b (e i) : ℤ) := by
  simp only [volume, expandedBox, PNat.mul_coe, Nat.cast_prod, Nat.cast_mul,
    Finset.prod_mul_distrib]
  ring

theorem sum_weighted_expanded_volumes {d : ℕ} (a b : ℕ+) (R : Box d) :
    (∑ e : MacroVariant d, macroVariantWeight e * (volume (expandedBox a b R e) : ℤ)) =
      (volume R : ℤ) * (2 * (a : ℤ) - (b : ℤ)) ^ d := by
  have hterm : ∀ e : MacroVariant d,
      macroVariantWeight e * (volume (expandedBox a b R e) : ℤ) =
        (volume R : ℤ) * ∏ i : Fin d,
          (if e i then (-1 : ℤ) else 2) * (macroSideScale a b (e i) : ℤ) := by
    intro e
    rw [volume_expandedBox, Finset.prod_mul_distrib]
    unfold macroVariantWeight
    ring
  simp_rw [hterm]
  rw [← Finset.mul_sum]
  have hprod := Fintype.prod_sum (fun (_i : Fin d) (e : Bool) =>
    (if e then (-1 : ℤ) else 2) * (macroSideScale a b e : ℤ))
  rw [← hprod]
  simp [macroSideScale, sub_eq_add_neg, add_comm]

theorem sum_weighted_expanded_volumes_eq {d : ℕ} (a b : ℕ+)
    (hab : 2 * (a : ℤ) - (b : ℤ) = 1) (R : Box d) :
    (∑ e : MacroVariant d, macroVariantWeight e * (volume (expandedBox a b R e) : ℤ)) =
      (volume R : ℤ) := by
  rw [sum_weighted_expanded_volumes, hab, one_pow, mul_one]

/-- The canonical positive scale `b = 2*a-1`. -/
def macroAlternateScale (a : ℕ+) : ℕ+ :=
  ⟨2 * (a : ℕ) - 1, by
    have ha : 0 < (a : ℕ) := a.property
    omega⟩

theorem macroAlternateScale_relation (a : ℕ+) :
    2 * (a : ℤ) - (macroAlternateScale a : ℤ) = 1 := by
  have ha : 0 < (a : ℕ) := a.property
  have hb : (macroAlternateScale a : ℕ) = 2 * (a : ℕ) - 1 := rfl
  have h : (macroAlternateScale a : ℕ) + 1 = 2 * (a : ℕ) := by omega
  have hz : 2 * (a : ℤ) = (macroAlternateScale a : ℤ) + 1 := by
    exact_mod_cast h.symm
  omega

/-- A fixed original Bezout vector gives a fixed coefficient for every variant.
The same vector works simultaneously for every allowed pair of macro scales. -/
theorem VolumeGCDOne.exists_uniform_macro_weights {d : ℕ}
    {palette : Finset (Box d)} (hV : VolumeGCDOne palette) :
    ∃ c : Box d → ℤ,
      (∑ R ∈ palette, c R * (volume R : ℤ) = 1) ∧
      ∀ a b : ℕ+, 2 * (a : ℤ) - (b : ℤ) = 1 →
        (∑ R ∈ palette, ∑ e : MacroVariant d,
          (c R * macroVariantWeight e) * (volume (expandedBox a b R e) : ℤ)) = 1 := by
  obtain ⟨c, hc⟩ := hV.exists_integer_volume_weights
  refine ⟨c, hc, ?_⟩
  intro a b hab
  calc
    _ = ∑ R ∈ palette, c R * (∑ e : MacroVariant d,
        macroVariantWeight e * (volume (expandedBox a b R e) : ℤ)) := by
      apply Finset.sum_congr rfl
      intro R _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro e _
      ring
    _ = 1 := by simpa only [sum_weighted_expanded_volumes_eq a b hab] using hc

theorem VolumeGCDOne.exists_canonical_macro_weights {d : ℕ}
    {palette : Finset (Box d)} (hV : VolumeGCDOne palette) :
    ∃ c : Box d → ℤ, ∀ a : ℕ+,
      (∑ R ∈ palette, ∑ e : MacroVariant d,
        (c R * macroVariantWeight e) *
          (volume (expandedBox a (macroAlternateScale a) R e) : ℤ)) = 1 := by
  obtain ⟨c, _, hc⟩ := hV.exists_uniform_macro_weights
  exact ⟨c, fun a => hc a (macroAlternateScale a) (macroAlternateScale_relation a)⟩

/-- The power-count form of the fixed coefficients displayed in the source. -/
theorem VolumeGCDOne.exists_uniform_macro_power_weights {d : ℕ}
    {palette : Finset (Box d)} (hV : VolumeGCDOne palette) :
    ∃ c : Box d → ℤ, ∀ a b : ℕ+, 2 * (a : ℤ) - (b : ℤ) = 1 →
      (∑ R ∈ palette, ∑ e : MacroVariant d,
        (c R * (2 : ℤ) ^ macroASideCount e * (-1 : ℤ) ^ macroBSideCount e) *
          (volume (expandedBox a b R e) : ℤ)) = 1 := by
  obtain ⟨c, _, hc⟩ := hV.exists_uniform_macro_weights
  refine ⟨c, fun a b hab => ?_⟩
  simpa only [macroVariantWeight_eq_powers, mul_assoc] using hc a b hab

/-- The finite alphabet of all independent a/b expansions. Coincident
variants are identified; their separate weights still add in the identity. -/
noncomputable def macroPalette {d : ℕ} (palette : Finset (Box d)) (a b : ℕ+) :
    Finset (Box d) := by
  classical
  exact palette.biUnion (fun R => Finset.univ.image (expandedBox a b R))

theorem expandedBox_mem_macroPalette {d : ℕ} {palette : Finset (Box d)}
    (a b : ℕ+) {R : Box d} (hR : R ∈ palette) (e : MacroVariant d) :
    expandedBox a b R e ∈ macroPalette palette a b := by
  classical
  simp only [macroPalette, Finset.mem_biUnion, Finset.mem_image, Finset.mem_univ,
    true_and]
  exact ⟨R, hR, e, rfl⟩

theorem VolumeGCDOne.macroPalette_gcdOne {d : ℕ} {palette : Finset (Box d)}
    (hV : VolumeGCDOne palette) (a b : ℕ+)
    (hab : 2 * (a : ℤ) - (b : ℤ) = 1) : VolumeGCDOne (macroPalette palette a b) := by
  classical
  obtain ⟨c, _, hc⟩ := hV.exists_uniform_macro_weights
  let g : ℕ := (macroPalette palette a b).gcd volume
  have hg : (g : ℤ) ∣ 1 := by
    rw [← hc a b hab]
    apply Finset.dvd_sum
    intro R hR
    apply Finset.dvd_sum
    intro e _
    apply dvd_mul_of_dvd_right
    exact Int.natCast_dvd_natCast.mpr
      (Finset.gcd_dvd (f := volume) (expandedBox_mem_macroPalette a b hR e))
  change g = 1
  exact Nat.dvd_one.mp (Int.natCast_dvd_natCast.mp hg)

theorem VolumeGCDOne.canonical_macroPalette {d : ℕ} {palette : Finset (Box d)}
    (hV : VolumeGCDOne palette) (a : ℕ+) :
    VolumeGCDOne (macroPalette palette a (macroAlternateScale a)) :=
  hV.macroPalette_gcdOne a (macroAlternateScale a) (macroAlternateScale_relation a)

end ContinuousRectangleTilings
