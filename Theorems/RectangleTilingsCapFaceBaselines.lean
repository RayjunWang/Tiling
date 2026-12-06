import Theorems.RectangleTilingsStationaryCollarExports
import Theorems.RectangleTilingsCustomProtectedWindows

/-! Locate each stationary collar outlet in the actual free extension. -/

set_option autoImplicit false
set_option maxHeartbeats 2200000
noncomputable section

namespace ContinuousRectangleTilings.StationaryColumnCollar

/-- Choose the baselines before the joint cap-family colouring. Any
outlet in the selected baseline neighborhood stays the prescribed
distance from the physical column. -/
theorem exists_stationaryCollar_faceBaselines (M : ℕ+) (outer inner : HalfOpenLatticeBox 3)
    (selected : Fin 3 → Bool) (f : Fin 3 × Bool) (radius space W : ℤ)
    (hR : 0 ≤ radius) (hSpace : 0 ≤ space)
    (hInner : ∀ j, 2 * radius + (M : ℤ) < inner.upper j - inner.lower j)
    (hGap : ∀ j b, let a := annularGridInterval outer inner j (some b)
      a.2 - a.1 = 0 ∨ a.2 - a.1 = W)
    (hFaces : ∀ j, (j, selected j) ∈ availableFaces outer inner)
    (hFace : f ∈ availableFaces outer inner)
    (hWide : space + 2 * radius + (M : ℤ) < W) (hPer : (M : ℤ) ∣ W) :
    let B := facePatch outer inner selected f
    B.lower f.1 < B.upper f.1 ∧ (M : ℤ) ∣ B.upper f.1 - B.lower f.1 ∧
    ∃ base : Site 3,
      (∀ j ≠ f.1, B.lower j + radius ≤ base j ∧ base j + radius < B.upper j ∧
        (M : ℤ) ∣ base j - B.lower j) ∧
      ∀ (Q : HalfOpenLatticeBox 3),
        (∀ j ≠ f.1, base j ≤ Q.lower j ∧ Q.upper j ≤ base j + radius) →
        Q.SeparatedBy inner space := by
  intro B
  let edge := nextAxis f.1
  have hEdge : edge ≠ f.1 := nextAxis_ne f.1
  have hCollar (g : Fin 3 × Bool) (hg : g ∈ availableFaces outer inner) :
      (annularGridInterval outer inner g.1 (some g.2)).2 -
        (annularGridInterval outer inner g.1 (some g.2)).1 = W := by
    have hPos := (Finset.mem_filter.mp hg).2
    exact (hGap g.1 g.2).resolve_left (by omega)
  obtain ⟨hLo, hHi⟩ := facePatch_support outer inner selected f
  have hNormal : B.upper f.1 - B.lower f.1 = W := by
    change (facePatch outer inner selected f).upper f.1 -
      (facePatch outer inner selected f).lower f.1 = W
    rw [hLo, hHi]
    exact hCollar f hFace
  have hM : (0 : ℤ) < (M : ℤ) := by exact_mod_cast M.pos
  have hEdgeLo : B.lower edge = if selected edge then inner.lower edge else outer.lower edge := by
    simp [B, edge, facePatch, HalfOpenLatticeBox.axisSlab]
  have hEdgeHi : B.upper edge = if selected edge then outer.upper edge else inner.upper edge := by
    simp [B, edge, facePatch, HalfOpenLatticeBox.axisSlab]
  have hOther (j : Fin 3) (hj : j ≠ f.1) (he : j ≠ edge) :
      B.lower j = inner.lower j ∧ B.upper j = inner.upper j := by
    simp [B, facePatch, HalfOpenLatticeBox.axisSlab, annularGridCell, faceCode,
      annularGridInterval, Function.update_of_ne hj, Function.update_of_ne he, edge] at *
  let span := inner.upper edge - inner.lower edge
  let near := roundUpMultiple (M : ℕ) radius
  let far := roundUpMultiple (M : ℕ) (span + space + radius)
  have hNear : (M : ℤ) ∣ near ∧ radius ≤ near ∧ near < radius + (M : ℤ) :=
    roundUpMultiple_spec M.pos radius
  have hFar : (M : ℤ) ∣ far ∧ span + space + radius ≤ far ∧ far < span + space + radius + (M : ℤ) :=
    roundUpMultiple_spec M.pos (span + space + radius)
  let offset (j : Fin 3) := if j = edge ∧ selected edge then far else near
  let base (j : Fin 3) := B.lower j + offset j
  have hSpan : 0 ≤ span := by
    have h := hInner edge
    unfold span
    omega
  have hEdgeWidth := hCollar (edge, selected edge) (hFaces edge)
  refine ⟨by omega, hNormal.symm ▸ hPer, base, ?_, ?_⟩
  · intro j hj
    change B.lower j + radius ≤ B.lower j + offset j ∧
      B.lower j + offset j + radius < B.upper j ∧ (M : ℤ) ∣ B.lower j + offset j - B.lower j
    rw [add_sub_cancel_left]
    by_cases he : j = edge
    · subst j
      cases h : selected edge
      · have hW : inner.lower edge - outer.lower edge = W := by
          simpa only [h, annularGridInterval] using hEdgeWidth
        simp only [offset, eq_self, true_and, h, Bool.false_eq_true, if_false]
        simp only [h, Bool.false_eq_true, if_false] at hEdgeLo hEdgeHi
        have h := hInner edge
        exact ⟨by omega, by omega, hNear.1⟩
      · have hW : outer.upper edge - inner.upper edge = W := by
          simpa only [h, annularGridInterval] using hEdgeWidth
        simp only [offset, eq_self, true_and, h, if_true]
        simp only [h, if_true] at hEdgeLo hEdgeHi
        have hSpan' : span = inner.upper edge - inner.lower edge := rfl
        exact ⟨by omega, by omega, hFar.1⟩
    · simp only [offset, he, false_and, if_false]
      obtain ⟨hl, hu⟩ := hOther j hj he
      have h := hInner j
      exact ⟨by omega, by omega, hNear.1⟩
  · intro Q hQ
    have h := hQ edge hEdge
    change B.lower edge + offset edge ≤ Q.lower edge ∧
      Q.upper edge ≤ B.lower edge + offset edge + radius at h
    use edge
    cases hSelected : selected edge
    · left
      have hW : inner.lower edge - outer.lower edge = W := by
        simpa only [hSelected, annularGridInterval] using hEdgeWidth
      simp only [offset, eq_self, true_and, hSelected, Bool.false_eq_true, if_false] at h
      simp only [hSelected, Bool.false_eq_true, if_false] at hEdgeLo
      omega
    · right
      simp only [offset, eq_self, true_and, hSelected, if_true] at h
      simp only [hSelected, if_true] at hEdgeLo
      have hSpan' : span = inner.upper edge - inner.lower edge := rfl
      omega

end ContinuousRectangleTilings.StationaryColumnCollar
