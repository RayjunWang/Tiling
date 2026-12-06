import Theorems.RectangleTilingsAuxiliaryPrimitiveBoundary
import Theorems.RectangleTilingsCapCollarPrimitives

/-! Preserve the fixed normal padding at every stationary collar outlet. -/

set_option autoImplicit false
set_option maxHeartbeats 1900000
noncomputable section

namespace ContinuousRectangleTilings.StationaryColumnCollar

theorem facePatch_normal_margin {B F : HalfOpenLatticeBox 3} (W : ℕ)
    (selected : Fin 3 → Bool) (side : Fin 3 × Bool) (pad : ℤ)
    (hF : F.IsNestedIn B) (hFat : ∀ j, pad ≤ F.upper j - F.lower j)
    (hBoundary : ∀ j,
      (F.lower j = B.lower j ∨ (W : ℤ) + pad ≤ F.lower j - B.lower j) ∧
      (F.upper j = B.upper j ∨ (W : ℤ) + pad ≤ B.upper j - F.upper j))
    (hSide : side ∈ availableFaces (ambientColumnCollar B F W) F) :
    let p := facePatch (ambientColumnCollar B F W) F selected side
    B.lower side.1 + pad ≤ p.lower side.1 ∧ p.upper side.1 + pad ≤ B.upper side.1 := by
  intro p
  obtain ⟨axis, sign⟩ := side
  change B.lower axis + pad ≤ p.lower axis ∧ p.upper axis + pad ≤ B.upper axis
  have hOpen := (Finset.mem_filter.mp hSide).2
  have hCut := facePatch_support (ambientColumnCollar B F W) F selected (axis, sign)
  change p.lower axis = (annularGridInterval (ambientColumnCollar B F W) F axis (some sign)).1 ∧
    p.upper axis = (annularGridInterval (ambientColumnCollar B F W) F axis (some sign)).2 at hCut
  have hFit := hF axis
  have hWide := hFat axis
  cases sign
  · change (ambientColumnCollar B F W).lower axis < F.lower axis at hOpen
    change p.lower axis = (ambientColumnCollar B F W).lower axis ∧ p.upper axis = F.lower axis at hCut
    have hContact : F.lower axis ≠ B.lower axis := by
      intro he
      simp only [ambientColumnCollar, he, if_true, lt_self_iff_false] at hOpen
    have hGap := (hBoundary axis).1.resolve_left hContact
    have hlo : (ambientColumnCollar B F W).lower axis = F.lower axis - (W : ℤ) := by
      simp [ambientColumnCollar, hContact]
    rw [hlo] at hCut
    exact ⟨by omega, by omega⟩
  · change F.upper axis < (ambientColumnCollar B F W).upper axis at hOpen
    change p.lower axis = F.upper axis ∧ p.upper axis = (ambientColumnCollar B F W).upper axis at hCut
    have hContact : F.upper axis ≠ B.upper axis := by
      intro he
      simp only [ambientColumnCollar, he, if_true, lt_self_iff_false] at hOpen
    have hGap := (hBoundary axis).2.resolve_left hContact
    have hhi : (ambientColumnCollar B F W).upper axis = F.upper axis + (W : ℤ) := by
      simp [ambientColumnCollar, hContact]
    rw [hhi] at hCut
    exact ⟨by omega, by omega⟩


/-- A nonempty available collar wing never moves a source endpoint
into the protected interval next to an ambient normal face. -/
theorem annularGridInterval_normal_margin {B F : HalfOpenLatticeBox 3} (W : ℕ)
    (axis : Fin 3) (side : Bool) (pad : ℤ)
    (hF : F.IsNestedIn B) (hFat : ∀ j, pad ≤ F.upper j - F.lower j)
    (hBoundary : ∀ j,
      (F.lower j = B.lower j ∨ (W : ℤ) + pad ≤ F.lower j - B.lower j) ∧
      (F.upper j = B.upper j ∨ (W : ℤ) + pad ≤ B.upper j - F.upper j))
    (hSide : (axis, side) ∈ availableFaces (ambientColumnCollar B F W) F) :
    let interval := annularGridInterval (ambientColumnCollar B F W) F axis (some side)
    B.lower axis + pad ≤ interval.1 ∧ interval.2 + pad ≤ B.upper axis := by
  let selection : Fin 3 → Bool := fun _ => false
  let patch := facePatch (ambientColumnCollar B F W) F selection (axis, side)
  have h := facePatch_normal_margin W selection (axis, side) pad hF hFat hBoundary hSide
  change B.lower axis + pad ≤ patch.lower axis ∧ patch.upper axis + pad ≤ B.upper axis at h
  have hp := facePatch_support (ambientColumnCollar B F W) F selection (axis, side)
  change patch.lower axis = _ ∧ patch.upper axis = _ at hp
  rw [hp.1, hp.2] at h
  exact h

end ContinuousRectangleTilings.StationaryColumnCollar
