import Theorems.RectangleTilingsOpenCornerExitExterior

/-! Choose actual bounded guard neighborhoods with literal ambient contact. -/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

/-- Choose an inward orientation for a guard with an assigned travel
budget. The near collar is clipped only at a literal ambient contact.
The other case uses exactly the prescribed positive collar. -/
theorem exists_inwardNativeGuard (ambient F : HalfOpenLatticeBox 3)
    (f reach : Fin 3 → ℕ) (near radius : ℕ)
    (hNested : F.IsNestedIn ambient) (hSize : ∀ j, F.upper j - F.lower j = (f j : ℤ))
    (hReach : ∀ j, f j < reach j) (hRadius : ∀ j, reach j ≤ radius) (hNearRadius : near ≤ radius)
    (hWidth : ∀ j, 2 * (reach j : ℤ) - (f j : ℤ) ≤ ambient.upper j - ambient.lower j)
    (hGap : ∀ j,
      (F.lower j = ambient.lower j ∨ (near : ℤ) ≤ F.lower j - ambient.lower j) ∧
      (F.upper j = ambient.upper j ∨ (near : ℤ) ≤ ambient.upper j - F.upper j)) :
    ∃ (s : Fin 3 → Bool) (G : HalfOpenLatticeBox 3),
      let a := openCornerAnchor F s
      F.IsNestedIn G ∧ G.IsNestedIn ambient ∧
      (∀ j, openCornerAmbientLo a s G j = 0 ∨ openCornerAmbientLo a s G j = -(near : ℤ)) ∧
      (∀ j, openCornerAmbientHi a s G j = (reach j : ℤ)) ∧
      (∀ j, F.lower j - (radius : ℤ) ≤ G.lower j ∧ G.upper j ≤ F.upper j + (radius : ℤ)) := by
  obtain ⟨s, hHull, _, _⟩ := exists_openCorner_inward_hull ambient F f reach hNested hSize hReach hWidth
  let a := openCornerAnchor F s
  let l (j : Fin 3) : ℤ :=
    if openCornerAmbientLo a s ambient j = 0 then 0 else -(near : ℤ)
  let G := openCornerBox a s l (fun j => (reach j : ℤ))
  have hLo (j : Fin 3) : l j = 0 ∨ l j = -(near : ℤ) := by
    by_cases he : openCornerAmbientLo a s ambient j = 0
    · exact Or.inl (if_pos he)
    · exact Or.inr (if_neg he)
  have hNlo (j : Fin 3) : (-(near : ℤ)) ≤ l j ∧ l j ≤ 0 := by
    have h : (0 : ℤ) ≤ near := Int.natCast_nonneg _
    rcases hLo j with h | h <;> omega
  have hMargin (j : Fin 3) : openCornerAmbientLo a s ambient j ≤ l j := by
    by_cases hj : openCornerAmbientLo a s ambient j = 0
    · simp [l, hj]
    · have h := hGap j
      cases hs : s j
      · have hn : F.lower j ≠ ambient.lower j := by
          intro he
          exact hj (by simp [a, openCornerAmbientLo, openCornerAnchor, hs, he])
        have h' := h.1.resolve_left hn
        simp [l, a, openCornerAmbientLo, openCornerAnchor, hs]
        omega
      · have hn : F.upper j ≠ ambient.upper j := by
          intro he
          exact hj (by simp [a, openCornerAmbientLo, openCornerAnchor, hs, he])
        have h' := h.2.resolve_left hn
        simp [l, a, openCornerAmbientLo, openCornerAnchor, hs]
        omega
  refine ⟨s, G, ?_, ?_, ?_, ?_, ?_⟩
  · intro j
    have hl := (hNlo j).2
    have hr : (f j : ℤ) < reach j := Int.ofNat_lt.mpr (hReach j)
    have hs := hSize j
    have hn := (hNested j).2.1
    cases hh : s j <;> simp [G, openCornerBox, a, openCornerAnchor, hh] <;> omega
  · intro j
    have h := hHull j
    have hn := hNlo j
    have hr : (0 : ℤ) ≤ reach j := Int.natCast_nonneg _
    have hp := hMargin j
    cases hs : s j <;>
      simp [G, a, openCornerHull, openCornerBox, openCornerAnchor, openCornerAmbientLo, hs] at h hp ⊢ <;> omega
  · intro j
    have he : openCornerAmbientLo a s G j = l j := by
      cases hs : s j <;> simp [G, openCornerBox, openCornerAmbientLo, hs]
    rw [he]
    exact hLo j
  · intro j
    cases hs : s j <;> simp [G, a, openCornerBox, openCornerAmbientHi, hs]
  · intro j
    have ha : (reach j : ℤ) ≤ radius := Int.ofNat_le.mpr (hRadius j)
    have hb : (near : ℤ) ≤ radius := Int.ofNat_le.mpr hNearRadius
    have hc := hNlo j
    have hn := (hNested j).2.1
    cases hs : s j <;> simp [G, a, openCornerBox, openCornerAnchor, hs] <;> omega

/-- Literal raw separation remains enough after each guard uses only
its own prescribed bounded enlargement. -/
theorem nativeGuards_disjoint_of_raw_separation
    (F R G H : HalfOpenLatticeBox 3) (ρ σ : ℕ)
    (hG : ∀ j, F.lower j - (ρ : ℤ) ≤ G.lower j ∧ G.upper j ≤ F.upper j + (ρ : ℤ))
    (hH : ∀ j, R.lower j - (σ : ℤ) ≤ H.lower j ∧ H.upper j ≤ R.upper j + (σ : ℤ))
    (hSep : F.SeparatedBy R ((ρ : ℤ) + (σ : ℤ))) :
    Disjoint G.cells H.cells := by
  obtain ⟨j, h | h⟩ := hSep
  all_goals
    apply Set.disjoint_left.mpr
    intro x hx hy
    have hv := hx j
    have hw := hy j
    have h₁ := hG j
    have h₂ := hH j
    omega

end ContinuousRectangleTilings
