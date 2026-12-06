import Theorems.RectangleTilingsCoarseCombCutReadback

/-! Read regular tube and room cuts against literal, possibly off-phase walls. -/
set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

theorem isCoarseAtlasCut_zero_of_mesh_or_wall (B : HalfOpenLatticeBox 3) (mesh fat : ℕ)
    (j : Fin 3) (x : ℤ) (hPhase : (mesh : ℤ) ∣ x)
    (hLo : x = B.lower j ∨ B.lower j + (fat : ℤ) ≤ x)
    (hHi : x = B.upper j ∨ x + (fat : ℤ) ≤ B.upper j) :
    IsCoarseAtlasCut B 0 mesh fat j x := by
  rcases hLo with h | hl
  · exact Or.inl h
  rcases hHi with h | hu
  · exact Or.inr (Or.inl h)
  have hm : Int.ModEq (mesh : ℤ) x ((0 : Site 3) j) := by
    apply Int.modEq_iff_dvd.mpr
    simpa using hPhase.neg_right
  exact Or.inr (Or.inr ⟨hm, hl, hu⟩)

/-- All actual room and link primitive endpoints are eligible cuts when
the rounded regular deck is strictly inside the literal ambient. -/
theorem HalfOpenLatticeBox.coarseAtlasCuts_zero_of_mesh_and_margin
    (B R : HalfOpenLatticeBox 3) (mesh fat : ℕ)
    (hWidth : ∀ j, R.lower j ≤ R.upper j)
    (hMargin : ∀ j, B.lower j + (fat : ℤ) ≤ R.lower j ∧ R.upper j + (fat : ℤ) ≤ B.upper j)
    (hPhase : ∀ j, (mesh : ℤ) ∣ R.lower j ∧ (mesh : ℤ) ∣ R.upper j) :
    ∀ j, IsCoarseAtlasCut B 0 mesh fat j (R.lower j) ∧ IsCoarseAtlasCut B 0 mesh fat j (R.upper j) := by
  intro j
  have h := hMargin j
  have hW := hWidth j
  exact ⟨isCoarseAtlasCut_zero_of_mesh_or_wall B mesh fat j _ (hPhase j).1 (Or.inr h.1) (Or.inr (by omega)),
    isCoarseAtlasCut_zero_of_mesh_or_wall B mesh fat j _ (hPhase j).2 (Or.inr (by omega)) (Or.inr h.2)⟩

end ContinuousRectangleTilings
