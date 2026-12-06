import Theorems.RectangleTilingsWideNativeOverlap

/-! An actual emitting subbox from a native/coarse transverse overlap. -/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

def emittingSubwindow (native receiver : HalfOpenLatticeBox 3) (axis : Fin 3) : HalfOpenLatticeBox 3 where
  lower j := if j = axis then native.lower j else max (native.lower j) (receiver.lower j)
  upper j := if j = axis then native.upper j else min (native.upper j) (receiver.upper j)

theorem emittingSubwindow_normal (native receiver : HalfOpenLatticeBox 3) (axis : Fin 3) :
    (emittingSubwindow native receiver axis).lower axis = native.lower axis ∧
    (emittingSubwindow native receiver axis).upper axis = native.upper axis := by
  simp [emittingSubwindow]

theorem emittingSubwindow_tangent (native receiver : HalfOpenLatticeBox 3) (axis : Fin 3)
    (j : Fin 3) (hj : j ≠ axis) :
    (emittingSubwindow native receiver axis).upper j - (emittingSubwindow native receiver axis).lower j =
      min (native.upper j) (receiver.upper j) - max (native.lower j) (receiver.lower j) := by
  simp only [emittingSubwindow, if_neg hj]

theorem emittingSubwindow_nested (native receiver : HalfOpenLatticeBox 3) (axis : Fin 3)
    (hNormal : native.lower axis ≤ native.upper axis)
    (hOverlap : ∀ j ≠ axis, 0 ≤ min (native.upper j) (receiver.upper j) -
      max (native.lower j) (receiver.lower j)) :
    (emittingSubwindow native receiver axis).IsNestedIn native ∧
    ∀ j ≠ axis, receiver.lower j ≤ (emittingSubwindow native receiver axis).lower j ∧
      (emittingSubwindow native receiver axis).upper j ≤ receiver.upper j := by
  constructor
  · intro j
    by_cases hj : j = axis
    · subst j
      simp only [emittingSubwindow, if_true]
      exact ⟨le_rfl, hNormal, le_rfl⟩
    · simp only [emittingSubwindow, if_neg hj]
      exact ⟨le_max_left _ _, sub_nonneg.mp (hOverlap j hj), min_le_left _ _⟩
  · intro j hj
    simp only [emittingSubwindow, if_neg hj]
    exact ⟨le_max_right _ _, min_le_right _ _⟩

/-- Choose a genuine emitting subbox after the late coarse receiver is
known. Its required tangential width is independent of native fatness. -/
theorem ExteriorFatChart.exists_emittingSubwindow {fat : ℕ} {region : Finset (Site 3)}
    (A : ExteriorFatChart fat region) (needed : ℕ) (R window receiver : HalfOpenLatticeBox 3)
    (axis : Fin 3) (reflected : Bool) (hFat : 0 < fat)
    (hInside : region ⊆ R.finsetCells) (hWindowNest : window.IsNestedIn R)
    (hWindowPos : ∀ j, window.lower j < window.upper j)
    (hWindowFace : if reflected then window.lower axis = R.lower axis else window.upper axis = R.upper axis)
    (hWindow : ∀ j ≠ axis, ((A.count * needed : ℕ) : ℤ) <
      min (window.upper j) (receiver.upper j) - max (window.lower j) (receiver.lower j))
    (hFree : ∀ x ∈ window.finsetCells, (if reflected then x axis = R.lower axis
      else x axis + 1 = R.upper axis) → x ∈ region) :
    ∃ (v : Fin A.count) (S : HalfOpenLatticeBox 3),
      S.IsNestedIn (A.cell v) ∧
      (if reflected then S.lower axis = R.lower axis else S.upper axis = R.upper axis) ∧
      S.upper axis - S.lower axis = (A.cell v).upper axis - (A.cell v).lower axis ∧
      (∀ j ≠ axis, (needed : ℤ) ≤ S.upper j - S.lower j) ∧
      ∀ j ≠ axis, receiver.lower j ≤ S.lower j ∧ S.upper j ≤ receiver.upper j := by
  obtain ⟨v, hFace, hOverlap⟩ := A.cell_with_wide_free_window_overlap needed R window receiver axis reflected
    hFat hInside hWindowNest hWindowPos hWindowFace hWindow hFree
  have hOrd : (A.cell v).lower axis ≤ (A.cell v).upper axis := by
    have hh := A.width v axis
    have hf : (0 : ℤ) < fat := Int.natCast_pos.mpr hFat
    omega
  have hOverlap0 (j : Fin 3) (hj : j ≠ axis) : 0 ≤
      min ((A.cell v).upper j) (receiver.upper j) - max ((A.cell v).lower j) (receiver.lower j) :=
    (Int.natCast_nonneg needed).trans (hOverlap j hj)
  let S := emittingSubwindow (A.cell v) receiver axis
  obtain ⟨hNested, hTangent⟩ := emittingSubwindow_nested (A.cell v) receiver axis hOrd hOverlap0
  refine ⟨v, S, hNested, ?_, ?_, ?_, hTangent⟩
  · simpa only [S, emittingSubwindow, if_true] using hFace
  · simp [S, emittingSubwindow]
  · intro j hj
    simpa only [S, emittingSubwindow_tangent _ _ _ j hj] using hOverlap j hj

end ContinuousRectangleTilings
