import Theorems.RectangleTilingsStretchedLongRunExit

/-! Preserve the actual tangential margin through literal run stretching. -/

set_option autoImplicit false

namespace ContinuousRectangleTilings

theorem SingleHoleContraction.stretchedPort_tangentWallMargin {M minimum D d gap : ℕ}
    {B physical cap : HalfOpenLatticeBox 3}
    (C : SingleHoleContraction M minimum B physical)
    (W : OrientedFatFaceFrame (fun b : Bool => if b then cap else C.base) D false true)
    (hLower : W.frame.lowerCell = false) (hDepth : d + gap ≤ D)
    (normal : Fin 4) (port : HalfOpenLatticeBox 4) (j : Fin 3) (hj : j ≠ W.frame.axis)
    (hPortL : C.stretch j ((W.frame.trim d gap hDepth).box.lower j) ≤ port.lower (normal.succAbove j))
    (hPortU : port.upper (normal.succAbove j) ≤ C.stretch j ((W.frame.trim d gap hDepth).box.upper j)) :
    ((D + gap : ℕ) : ℤ) ≤ port.lower (normal.succAbove j) - B.lower j ∧
      ((D + gap : ℕ) : ℤ) ≤ B.upper j - port.upper (normal.succAbove j) := by
  have h := W.frame.inset j hj
  simp only [hLower, Bool.false_eq_true, if_false] at h
  have hTrim := W.frame.trim_clearance d gap hDepth j
  have hSafe := C.trimmed_stretch_inside_frame j
    (fL := C.base.lower j) (fU := C.base.upper j) (gap := ((D + gap : ℕ) : ℤ))
    (Int.natCast_nonneg _)
    (by push_cast; have hL := h.1; have ht := hTrim.1; omega)
    (by push_cast; have hU := h.2.2.1; have ht := hTrim.2; omega) hPortL hPortU
  have hl : C.stretch j (C.base.lower j) = B.lower j := congrArg (fun R => R.lower j) C.ambient_exact
  have hu : C.stretch j (C.base.upper j) = B.upper j := congrArg (fun R => R.upper j) C.ambient_exact
  rw [hl, hu] at hSafe
  exact ⟨by omega, by omega⟩

end ContinuousRectangleTilings
