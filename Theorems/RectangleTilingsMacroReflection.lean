import Theorems.RectangleTilingsReflections
import Theorems.RectangleTilingsParticleMacroGrid

/-! Reflection reverses the exact macro-grid indices on one axis. -/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings.TypedParticle

theorem reflect_axisSlab_same (B : HalfOpenLatticeBox 2) (axis : Fin 2) (c lo hi : ℤ) :
    (B.axisSlab axis lo hi).reflect axis c =
      (B.reflect axis c).axisSlab axis (c - hi) (c - lo) := by
  apply HalfOpenLatticeBox.ext <;> funext i <;>
    by_cases h : i = axis <;>
    simp [HalfOpenLatticeBox.reflect, HalfOpenLatticeBox.axisSlab, h]

theorem reflect_translate_same (B : HalfOpenLatticeBox 2) (axis : Fin 2) (c D : ℤ) :
    (B.translate (Pi.single axis D)).reflect axis c =
      (B.reflect axis c).translate (Pi.single axis (-D)) := by
  apply HalfOpenLatticeBox.ext <;> funext i <;>
    by_cases h : i = axis <;>
    simp [HalfOpenLatticeBox.reflect, HalfOpenLatticeBox.translate, h]
  all_goals ring

def reflectedMacroAnchor (p : Site 2) (a : ℕ) (sizes : Box 2) (axis : Fin 2) (c : ℤ) : Site 2 :=
  Function.update p axis (c - p axis - ((a * (sizes axis : ℕ) : ℕ) : ℤ))

def reflectedMacroOffset {sizes : Box 2} (axis : Fin 2) (o : Offset sizes) : Offset sizes :=
  Function.update o axis (Fin.rev (o axis))

theorem reflectedMacroOffset_involutive (sizes : Box 2) (axis : Fin 2) :
    Function.Involutive (reflectedMacroOffset (sizes := sizes) axis) := by
  intro x
  funext i
  by_cases h : i = axis
  · subst i
    simp [reflectedMacroOffset]
  · simp [reflectedMacroOffset, Function.update_of_ne h]

theorem macroGridBox_reflect (p : Site 2) (a : ℕ) (sizes : Box 2) (axis : Fin 2) (c : ℤ) :
    (macroGridBox p a sizes).reflect axis c = macroGridBox (reflectedMacroAnchor p a sizes axis c) a sizes := by
  apply HalfOpenLatticeBox.ext <;> funext i <;>
    by_cases hi : i = axis
  · subst i
    simp [macroGridBox, runGeometryBox, HalfOpenLatticeBox.reflect, reflectedMacroAnchor]
    ring
  · simp [macroGridBox, runGeometryBox, HalfOpenLatticeBox.reflect, reflectedMacroAnchor, Function.update_of_ne hi]
  · subst i
    simp [macroGridBox, runGeometryBox, HalfOpenLatticeBox.reflect, reflectedMacroAnchor]
  · simp [macroGridBox, runGeometryBox, HalfOpenLatticeBox.reflect, reflectedMacroAnchor, Function.update_of_ne hi]

private theorem reflected_index_cast {N : ℕ} (i : Fin N) :
    ((Fin.rev i).val : ℤ) = (N : ℤ) - 1 - (i.val : ℤ) := by
  rw [Fin.val_rev, Nat.cast_sub (show i.val + 1 ≤ N from i.isLt), Nat.cast_add, Nat.cast_one]
  ring

theorem macroCellBox_reflect (p : Site 2) (a : ℕ) (sizes : Box 2) (axis : Fin 2) (c : ℤ)
    (o : Offset sizes) :
    (macroCellBox p a o).reflect axis c =
      macroCellBox (reflectedMacroAnchor p a sizes axis c) a (reflectedMacroOffset axis o) := by
  apply HalfOpenLatticeBox.ext <;> funext i <;>
    by_cases hi : i = axis
  · subst i
    simp only [macroCellBox, runGeometryBox, HalfOpenLatticeBox.reflect, macroCellAnchor,
      reflectedMacroAnchor, reflectedMacroOffset, Function.update_self, Nat.cast_mul, reflected_index_cast]
    ring
  · simp [macroCellBox, runGeometryBox, HalfOpenLatticeBox.reflect, macroCellAnchor,
      reflectedMacroAnchor, reflectedMacroOffset, Function.update_of_ne hi]
  · subst i
    simp only [macroCellBox, runGeometryBox, HalfOpenLatticeBox.reflect, macroCellAnchor,
      reflectedMacroAnchor, reflectedMacroOffset, Function.update_self, Nat.cast_mul, reflected_index_cast]
    ring
  · simp [macroCellBox, runGeometryBox, HalfOpenLatticeBox.reflect, macroCellAnchor,
      reflectedMacroAnchor, reflectedMacroOffset, Function.update_of_ne hi]

end ContinuousRectangleTilings.TypedParticle
