import Theorems.RectangleTilingsBarPotential
import Theorems.RectangleTilingsCyclicReduction
import Mathlib.GroupTheory.OrderOfElement

/-!
# Periodic bar cocycle loops

The two axis periods commute under the actual cocycle. If the period is
one modulo both lengths, the product has two nontrivial residues, whereas
every torsion element has at least one trivial residue.
-/

set_option autoImplicit false

namespace ContinuousRectangleTilings

namespace ReducedWords

universe u

/-- A torsion element in the binary coproduct is conjugate into a factor.
A reduced cyclic core with different endpoint factors has positive linear
power growth. -/
theorem conjugate_into_factor_of_isOfFinOrder {A B : Type u} [Group A] [Group B]
    [DecidableEq A] [DecidableEq B] (g : Monoid.Coprod A B) (hg : IsOfFinOrder g) :
    (∃ (a : Monoid.Coprod A B) (x : A), g = a * Monoid.Coprod.inl x * a⁻¹) ∨
    (∃ (a : Monoid.Coprod A B) (y : B), g = a * Monoid.Coprod.inr y * a⁻¹) := by
  obtain ⟨a, c, hconj, hc⟩ := exists_cyclic_reduction A B g
  rcases hc with rfl | ⟨x, rfl⟩ | ⟨y, rfl⟩ | ⟨i, j, w, hij, rfl⟩
  · exact Or.inl ⟨a, 1, by simpa only [map_one] using hconj⟩
  · exact Or.inl ⟨a, x, hconj⟩
  · exact Or.inr ⟨a, y, hconj⟩
  · obtain ⟨n, hn, hpow⟩ := hg.exists_pow_eq_one
    let core := (binaryIndexedEquiv A B).symm w.prod
    change g = a * core * a⁻¹ at hconj
    rw [hconj, conj_pow] at hpow
    have hcore : core ^ n = 1 := by
      calc
        core ^ n = a⁻¹ * (a * core ^ n * a⁻¹) * a := by group
        _ = 1 := by rw [hpow]; simp
    have hlen : length A B (core ^ n) = n * w.toList.length := length_cyclic_pow A B w hij n
    rw [hcore, length_one] at hlen
    exact False.elim ((Nat.ne_of_gt (Nat.mul_pos hn (neWord_length_pos w))) hlen.symm)

end ReducedWords

namespace BarFreeProduct

theorem residues_conjugate {p q : ℕ} (a g : BarFreeProduct p q) :
    residues (a * g * a⁻¹) = residues g := by
  simp [mul_assoc]

theorem residue_eq_one_of_isOfFinOrder {p q : ℕ} (g : BarFreeProduct p q)
    (hg : IsOfFinOrder g) : (residues g).1 = 1 ∨ (residues g).2 = 1 := by
  rcases ReducedWords.conjugate_into_factor_of_isOfFinOrder g hg with
    ⟨a, x, h⟩ | ⟨a, y, h⟩
  · right
    rw [h, residues_conjugate, residues, Monoid.Coprod.toProd_apply_inl]
  · left
    rw [h, residues_conjugate, residues, Monoid.Coprod.toProd_apply_inr]

theorem not_isOfFinOrder_of_both_residues {p q : ℕ} (g : BarFreeProduct p q)
    (hleft : (residues g).1 ≠ 1) (hright : (residues g).2 ≠ 1) : ¬ IsOfFinOrder g := by
  intro hg
  exact (residue_eq_one_of_isOfFinOrder g hg).elim hleft hright

end BarFreeProduct

namespace BarCocycle

open BarFreeProduct

private theorem shiftTiling_neg_eq_of_eq {d : ℕ} {P : Finset (Box d)} (g : Site d)
    (x : TilingSpace P) (h : shiftTiling g x = x) : shiftTiling (-g) x = x := by
  apply Subtype.ext
  funext u
  have hu := congrArg (fun z : TilingSpace P => z.val (u + g)) h
  change x.val (u + g - g) = x.val (u + g) at hu
  change x.val (u - -g) = x.val u
  simpa only [sub_neg_eq_add, add_sub_cancel_right] using hu.symm

/-- The actual cocycle loop values along two periods of the same tiling commute. -/
theorem periodic_barPotentials_commute {p q : ℕ+} (x : TilingSpace (palette p q)) (m : ℤ)
    (hh : shiftTiling (![m, 0] : Site 2) x = x)
    (hv : shiftTiling (![0, m] : Site 2) x = x) :
    Commute ((barGridEdges x).potential m 0) ((barGridEdges x).potential 0 m) := by
  have hhor := barPotential_add x m 0 0 m
  have hver := barPotential_add x 0 m m 0
  simp only [add_zero, zero_add, shiftTiling_neg_eq_of_eq _ _ hh] at hhor
  simp only [add_zero, zero_add, shiftTiling_neg_eq_of_eq _ _ hv] at hver
  exact hhor.symm.trans hver

theorem residues_horizontal_axis_of_modEq_one {p q : ℕ+} (x : TilingSpace (palette p q))
    (m : ℕ) (hm : Nat.ModEq (p : ℕ) m 1) :
    residues ((barGridEdges x).potential (m : ℤ) 0) = (Multiplicative.ofAdd 1, 1) := by
  have hc : (m : ZMod (p : ℕ)) = 1 := by
    simpa only [Nat.cast_one] using (ZMod.natCast_eq_natCast_iff m 1 (p : ℕ)).2 hm
  simp [residues_barPotential, hc]

theorem residues_vertical_axis_of_modEq_one {p q : ℕ+} (x : TilingSpace (palette p q))
    (m : ℕ) (hm : Nat.ModEq (q : ℕ) m 1) :
    residues ((barGridEdges x).potential 0 (m : ℤ)) = (1, Multiplicative.ofAdd 1) := by
  have hc : (m : ZMod (q : ℕ)) = 1 := by
    simpa only [Nat.cast_one] using (ZMod.natCast_eq_natCast_iff m 1 (q : ℕ)).2 hm
  simp [residues_barPotential, hc]

/-- The product of the two axial cocycle values has infinite order when the
axis displacement is one modulo both bar lengths. -/
theorem periodic_barPotentials_mul_infiniteOrder {p q : ℕ+} (hp : 1 < (p : ℕ)) (hq : 1 < (q : ℕ))
    (x : TilingSpace (palette p q)) (m : ℕ)
    (hmp : Nat.ModEq (p : ℕ) m 1) (hmq : Nat.ModEq (q : ℕ) m 1) :
    ¬ IsOfFinOrder (((barGridEdges x).potential (m : ℤ) 0) *
      ((barGridEdges x).potential 0 (m : ℤ))) := by
  letI : Fact (1 < (p : ℕ)) := ⟨hp⟩
  letI : Fact (1 < (q : ℕ)) := ⟨hq⟩
  let H := (barGridEdges x).potential (m : ℤ) 0
  let V := (barGridEdges x).potential 0 (m : ℤ)
  have hH : residues H = (Multiplicative.ofAdd 1, 1) := residues_horizontal_axis_of_modEq_one x m hmp
  have hV : residues V = (1, Multiplicative.ofAdd 1) := residues_vertical_axis_of_modEq_one x m hmq
  have hleft : Multiplicative.ofAdd (1 : ZMod (p : ℕ)) ≠ 1 :=
    fun h => one_ne_zero (congrArg (fun z : Multiplicative (ZMod (p : ℕ)) => z.toAdd) h)
  have hright : Multiplicative.ofAdd (1 : ZMod (q : ℕ)) ≠ 1 :=
    fun h => one_ne_zero (congrArg (fun z : Multiplicative (ZMod (q : ℕ)) => z.toAdd) h)
  change ¬ IsOfFinOrder (H * V)
  apply not_isOfFinOrder_of_both_residues
  · rw [map_mul, hH, hV]
    simpa only [Prod.fst_mul, mul_one] using hleft
  · rw [map_mul, hH, hV]
    simpa only [Prod.snd_mul, one_mul] using hright

/-- If a full horizontal and vertical period is one modulo both bar lengths,
at least one period loop of the bar cocycle has infinite order. -/
theorem periodic_barPotentials_infiniteOrder {p q : ℕ+} (hp : 1 < (p : ℕ)) (hq : 1 < (q : ℕ))
    (x : TilingSpace (palette p q)) (m : ℕ)
    (hmp : Nat.ModEq (p : ℕ) m 1) (hmq : Nat.ModEq (q : ℕ) m 1)
    (hh : shiftTiling (![(m : ℤ), 0] : Site 2) x = x)
    (hv : shiftTiling (![0, (m : ℤ)] : Site 2) x = x) :
    ¬ IsOfFinOrder ((barGridEdges x).potential (m : ℤ) 0) ∨
    ¬ IsOfFinOrder ((barGridEdges x).potential 0 (m : ℤ)) := by
  let H := (barGridEdges x).potential (m : ℤ) 0
  let V := (barGridEdges x).potential 0 (m : ℤ)
  have hcomm : Commute H V := periodic_barPotentials_commute x m hh hv
  change ¬ IsOfFinOrder H ∨ ¬ IsOfFinOrder V
  by_cases htH : IsOfFinOrder H
  · right
    intro htV
    exact periodic_barPotentials_mul_infiniteOrder hp hq x m hmp hmq
      (hcomm.isOfFinOrder_mul htH htV)
  · exact Or.inl htH

end BarCocycle

end ContinuousRectangleTilings
