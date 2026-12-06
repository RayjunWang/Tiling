import Theorems.RectangleTilingsLongHoleExitFrameFloor

/-! Two independent transverse windows on the same original export face. -/

set_option autoImplicit false

namespace ContinuousRectangleTilings

/-- Narrow one tangent of a face frame without changing its incident
cells or the thickness of its normal crossing. -/
def OrientedFatFaceFrame.restrictTangent {V : Type} {cell : V → HalfOpenLatticeBox 3}
    {D : ℕ} {s t : V} (F : OrientedFatFaceFrame cell D s t)
    (axis : Fin 3) (ha : axis ≠ F.frame.axis) (lo hi : ℤ)
    (hl : F.frame.box.lower axis ≤ lo) (hu : hi ≤ F.frame.box.upper axis) :
    OrientedFatFaceFrame cell D s t where
  frame :=
    { F.frame with
      box := F.frame.box.axisSlab axis lo hi
      boxLower := by simpa [HalfOpenLatticeBox.axisSlab, Function.update_of_ne ha.symm] using F.frame.boxLower
      boxUpper := by simpa [HalfOpenLatticeBox.axisSlab, Function.update_of_ne ha.symm] using F.frame.boxUpper
      lowerDepth := by simpa [HalfOpenLatticeBox.axisSlab, Function.update_of_ne ha.symm] using F.frame.lowerDepth
      upperDepth := by simpa [HalfOpenLatticeBox.axisSlab, Function.update_of_ne ha.symm] using F.frame.upperDepth
      inset := by
        intro j hj
        obtain ⟨h₁, h₂, h₃, h₄⟩ := F.frame.inset j hj
        by_cases hj' : j = axis
        · subst j
          simp only [HalfOpenLatticeBox.axisSlab, Function.update_self]
          exact ⟨h₁.trans hl, h₂.trans hl, by linarith only [hu, h₃],
            by linarith only [hu, h₄]⟩
        · simpa only [HalfOpenLatticeBox.axisSlab, Function.update_of_ne hj'] using And.intro h₁ (And.intro h₂ (And.intro h₃ h₄)) }
  incident := F.incident

theorem HalfOpenLatticeBox.exists_two_separated_upperExitFrames
    (B : HalfOpenLatticeBox 3) (exit tangent : Fin 3) (hAxis : tangent ≠ exit)
    (D : ℕ) (width clearance : ℤ) (hW : 0 ≤ width)
    (hDepth : (D : ℤ) ≤ B.upper exit - B.lower exit)
    (hLong : 2 * width + clearance + 2 * (D : ℤ) ≤ B.upper tangent - B.lower tangent)
    (hOther : ∀ j ≠ exit, j ≠ tangent → width + 2 * (D : ℤ) ≤ B.upper j - B.lower j)
    (hClear : 0 ≤ clearance) :
    ∃ cap : HalfOpenLatticeBox 3,
      ∃ L R : OrientedFatFaceFrame (fun b : Bool => if b then cap else B) D false true,
        L.frame.axis = exit ∧ R.frame.axis = exit ∧
        L.frame.level = B.upper exit ∧ R.frame.level = B.upper exit ∧
        L.frame.box.lower exit = B.upper exit - (D : ℤ) ∧
        R.frame.box.lower exit = B.upper exit - (D : ℤ) ∧
        L.frame.box.upper tangent + clearance ≤ R.frame.box.lower tangent ∧
        (∀ j ≠ exit, width ≤ L.frame.box.upper j - L.frame.box.lower j) ∧
        (∀ j ≠ exit, width ≤ R.frame.box.upper j - R.frame.box.lower j) := by
  obtain ⟨cap, F, hF, hLevel, hLower, hWidths, _⟩ := B.exists_upperExitFrame exit D hDepth
  have hT : tangent ≠ F.frame.axis := hF.symm ▸ hAxis
  let lo := F.frame.box.lower tangent
  let hi := F.frame.box.upper tangent
  have hs : 2 * width + clearance ≤ hi - lo := by
    dsimp only [hi, lo]
    rw [hWidths tangent hAxis]
    omega
  have hL : lo + width ≤ hi := by omega
  have hR : lo ≤ hi - width := by omega
  let L := F.restrictTangent tangent hT lo (lo + width) le_rfl hL
  let R := F.restrictTangent tangent hT (hi - width) hi hR le_rfl
  refine ⟨cap, L, R, hF, hF, hLevel, hLevel, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [L, OrientedFatFaceFrame.restrictTangent, HalfOpenLatticeBox.axisSlab, Function.update_of_ne hAxis.symm] using hLower
  · simpa [R, OrientedFatFaceFrame.restrictTangent, HalfOpenLatticeBox.axisSlab, Function.update_of_ne hAxis.symm] using hLower
  · change (F.frame.box.axisSlab tangent lo (lo + width)).upper tangent + clearance ≤
      (F.frame.box.axisSlab tangent (hi - width) hi).lower tangent
    simp only [HalfOpenLatticeBox.axisSlab, Function.update_self]
    omega
  · intro j hj
    by_cases h : j = tangent
    · subst j
      change width ≤ (F.frame.box.axisSlab tangent lo (lo + width)).upper tangent -
        (F.frame.box.axisSlab tangent lo (lo + width)).lower tangent
      simp [HalfOpenLatticeBox.axisSlab]
    · change width ≤ (F.frame.box.axisSlab tangent lo (lo + width)).upper j -
        (F.frame.box.axisSlab tangent lo (lo + width)).lower j
      simp only [HalfOpenLatticeBox.axisSlab, Function.update_of_ne h, hWidths j hj]
      have hw := hOther j hj h
      omega
  · intro j hj
    by_cases h : j = tangent
    · subst j
      change width ≤ (F.frame.box.axisSlab tangent (hi - width) hi).upper tangent -
        (F.frame.box.axisSlab tangent (hi - width) hi).lower tangent
      simp [HalfOpenLatticeBox.axisSlab]
    · change width ≤ (F.frame.box.axisSlab tangent (hi - width) hi).upper j -
        (F.frame.box.axisSlab tangent (hi - width) hi).lower j
      simp only [HalfOpenLatticeBox.axisSlab, Function.update_of_ne h, hWidths j hj]
      have hw := hOther j hj h
      omega

end ContinuousRectangleTilings