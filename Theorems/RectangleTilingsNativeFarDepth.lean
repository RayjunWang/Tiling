import Theorems.RectangleTilingsRetainedGridWindows

/-! Literal far-plane endpoint gaps give every incident native cell enough depth. -/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

theorem ExteriorFatChart.far_face_depth_of_grid {fat : ℤ} {region : Finset (Site 3)}
    (A : ExteriorFatChart fat region) (levels : Fin 3 → Finset ℤ)
    (hGrid : ∀ v, (A.cell v).IsGridCell levels)
    (R : HalfOpenLatticeBox 3) (axis : Fin 3) (reflected : Bool) (depth : ℕ)
    (hEndGap : ∀ x ∈ levels axis, if reflected then R.lower axis < x → (depth : ℤ) ≤ x - R.lower axis
      else x < R.upper axis → (depth : ℤ) ≤ R.upper axis - x) :
    ∀ v, (if reflected then (A.cell v).lower axis = R.lower axis
      else (A.cell v).upper axis = R.upper axis) →
      (depth : ℤ) ≤ (A.cell v).upper axis - (A.cell v).lower axis := by
  intro v hFace
  have hCell := hGrid v axis
  cases reflected
  · simp only [Bool.false_eq_true, if_false] at hFace hEndGap
    have hh := hEndGap _ hCell.1 (by rw [← hFace]; exact hCell.2.2.1)
    rwa [hFace]
  · simp only [if_true] at hFace hEndGap
    have hh := hEndGap _ hCell.2.1 (by rw [← hFace]; exact hCell.2.2.1)
    rwa [hFace]

end ContinuousRectangleTilings
