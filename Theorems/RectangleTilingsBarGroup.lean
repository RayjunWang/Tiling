import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.Coprod.Basic

set_option autoImplicit false

namespace ContinuousRectangleTilings

/-- The free product of the two cyclic groups for bars of lengths p and q. -/
abbrev BarFreeProduct (p q : ℕ) :=
  Monoid.Coprod (Multiplicative (ZMod p)) (Multiplicative (ZMod q))

namespace BarFreeProduct

variable {p q : ℕ}

def horizontalGenerator : BarFreeProduct p q :=
  Monoid.Coprod.inl (Multiplicative.ofAdd (1 : ZMod p))

def verticalGenerator : BarFreeProduct p q :=
  Monoid.Coprod.inr (Multiplicative.ofAdd (1 : ZMod q))

@[simp] theorem horizontalGenerator_pow :
    (horizontalGenerator : BarFreeProduct p q) ^ p = 1 := by
  unfold horizontalGenerator
  rw [← map_pow, ← ofAdd_nsmul]
  simp [nsmul_eq_mul]

@[simp] theorem verticalGenerator_pow :
    (verticalGenerator : BarFreeProduct p q) ^ q = 1 := by
  unfold verticalGenerator
  rw [← map_pow, ← ofAdd_nsmul]
  simp [nsmul_eq_mul]

/-- The two residue classes obtained by projecting to the cyclic factors. -/
def residues :
    BarFreeProduct p q →* Multiplicative (ZMod p) × Multiplicative (ZMod q) :=
  Monoid.Coprod.toProd

@[simp] theorem residues_horizontal :
    residues (horizontalGenerator : BarFreeProduct p q) = (Multiplicative.ofAdd 1, 1) :=
  Monoid.Coprod.toProd_apply_inl _

@[simp] theorem residues_vertical :
    residues (verticalGenerator : BarFreeProduct p q) = (1, Multiplicative.ofAdd 1) :=
  Monoid.Coprod.toProd_apply_inr _

end BarFreeProduct

end ContinuousRectangleTilings
