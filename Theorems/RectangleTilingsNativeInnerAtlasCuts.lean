import Theorems.RectangleTilingsPaddedWideGuardAssembly

/-! Coarse readback for the inner native enclosure at its literal wall. -/
set_option autoImplicit false
set_option maxHeartbeats 2500000
noncomputable section

namespace ContinuousRectangleTilings

/-- The actual near wall is copied when the guard contacts it. In the
interior both endpoint phases, including the guard-endpoint branch of
the rounding proof, belong to the common absolute coarse atlas. -/
theorem nativeInnerEnclosure_atlasCuts_zero
    (B G : HalfOpenLatticeBox 3) (a : Site 3) (s : Fin 3 → Bool)
    (lo hi : Site 3) (mesh fat : ℕ) (hFat : 0 < fat)
    (hG : G.IsNestedIn B)
    (hCut : ∀ j, IsCoarseAtlasCut B 0 mesh fat j (G.lower j) ∧ IsCoarseAtlasCut B 0 mesh fat j (G.upper j))
    (hFar : ∀ j, if s j then B.lower j + (fat : ℤ) ≤ G.lower j else G.upper j + (fat : ℤ) ≤ B.upper j)
    (hWall : ∀ j, (if s j then G.upper j = B.upper j else G.lower j = B.lower j) →
      openCornerAmbientLo a s G j = 0)
    (hLo : ∀ j, lo j ≤ 0)
    (hWidth : ∀ j, (fat : ℤ) ≤ hi j - lo j)
    (hPhaseHigh : ∀ j, (mesh : ℤ) ∣ physicalChartCut a s j (hi j))
    (hPhaseLow : ∀ j, lo j = openCornerAmbientLo a s G j ∨ (mesh : ℤ) ∣ physicalChartCut a s j (lo j)) :
    let R := openCornerBox a s lo hi
    R.IsNestedIn G →
    ∀ j, IsCoarseAtlasCut B 0 mesh fat j (R.lower j) ∧ IsCoarseAtlasCut B 0 mesh fat j (R.upper j) := by
  intro R hR j
  have hD : ∀ x : ℤ, (mesh : ℤ) ∣ x → Int.ModEq (mesh : ℤ) x ((0 : Site 3) j) := by
    intro x hx
    apply Int.modEq_iff_dvd.mpr
    simpa using hx.neg_right
  have hHi := hD _ (hPhaseHigh j)
  have hLo' := hLo j
  have hFat' := Int.natCast_pos.mpr hFat
  have hW : (fat : ℤ) ≤ R.upper j - R.lower j := by
    rw [show R.upper j - R.lower j = hi j - lo j from openCornerBox_width a s lo hi j]
    exact hWidth j
  have hR' := hR j
  have hG' := hG j
  have hF := hFar j
  have hNear := hWall j
  have hPL := hPhaseLow j
  have hOuter := hCut j
  cases hs : s j
  · simp only [hs, Bool.false_eq_true, if_false] at hF hNear
    have hRlo : R.lower j = a j + lo j := by simp [R, openCornerBox, hs]
    have hRhi : R.upper j = a j + hi j := by simp [R, openCornerBox, hs]
    have hFM : Int.ModEq (mesh : ℤ) (R.upper j) ((0 : Site 3) j) := by
      simpa only [physicalChartCut, hs, Bool.false_eq_true, if_false, hRhi] using hHi
    refine ⟨?_, Or.inr (Or.inr ⟨hFM, by omega, by omega⟩)⟩
    by_cases hWall' : G.lower j = B.lower j
    · have he := hNear hWall'
      simp only [openCornerAmbientLo, hs, Bool.false_eq_true, if_false] at he
      exact Or.inl (by omega)
    · rcases hOuter.1 with he | he | hreg
      · exact (hWall' he).elim
      · omega
      · have hMod : Int.ModEq (mesh : ℤ) (R.lower j) ((0 : Site 3) j) := by
          rcases hPL with he | he
          · simp only [openCornerAmbientLo, hs, Bool.false_eq_true, if_false] at he
            have h : R.lower j = G.lower j := by omega
            exact h ▸ hreg.1
          · simpa only [physicalChartCut, hs, Bool.false_eq_true, if_false, hRlo] using hD _ he
        exact Or.inr (Or.inr ⟨hMod, by omega, by omega⟩)
  · simp only [hs, if_true] at hF hNear
    have hRlo : R.lower j = a j - hi j := by simp [R, openCornerBox, hs]
    have hRhi : R.upper j = a j - lo j := by simp [R, openCornerBox, hs]
    have hFM : Int.ModEq (mesh : ℤ) (R.lower j) ((0 : Site 3) j) := by
      simpa only [physicalChartCut, hs, if_true, hRlo] using hHi
    refine ⟨Or.inr (Or.inr ⟨hFM, by omega, by omega⟩), ?_⟩
    by_cases hWall' : G.upper j = B.upper j
    · have he := hNear hWall'
      simp only [openCornerAmbientLo, hs, if_true] at he
      exact Or.inr (Or.inl (by omega))
    · rcases hOuter.2 with he | he | hreg
      · omega
      · exact (hWall' he).elim
      · have hMod : Int.ModEq (mesh : ℤ) (R.upper j) ((0 : Site 3) j) := by
          rcases hPL with he | he
          · simp only [openCornerAmbientLo, hs, if_true] at he
            have h : R.upper j = G.upper j := by omega
            exact h ▸ hreg.1
          · simpa only [physicalChartCut, hs, if_true, hRhi] using hD _ he
        exact Or.inr (Or.inr ⟨hMod, by omega, by omega⟩)

end ContinuousRectangleTilings
