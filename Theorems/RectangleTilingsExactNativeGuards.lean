import Theorems.RectangleTilingsInwardNativeGuards

/-! Exact ambient wall readback for the padded native guard. -/
set_option autoImplicit false
set_option maxHeartbeats 2500000
noncomputable section

namespace ContinuousRectangleTilings

/-- The prescribed near-side allowance is clipped exactly at an original
ambient wall. This keeps the exceptional endpoint in the common coarse
atlas when the literal original wall is off phase. -/
theorem exists_exactInwardNativeGuard (ambient F : HalfOpenLatticeBox 3)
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
      (∀ j, openCornerAmbientLo a s G j =
        if openCornerAmbientLo a s ambient j = 0 then 0 else -(near : ℤ)) ∧
      (∀ j, openCornerAmbientHi a s G j = (reach j : ℤ)) ∧
      (∀ j, F.lower j - (G.lower j) ≤ (radius : ℤ) ∧ G.upper j - F.upper j ≤ (radius : ℤ)) := by
  obtain ⟨s, H, _, hHB, _, hEnd, _⟩ :=
    exists_inwardNativeGuard ambient F f reach near radius hNested hSize hReach hRadius hNearRadius hWidth hGap
  let a := openCornerAnchor F s
  let lo (j : Fin 3) := if openCornerAmbientLo a s ambient j = 0 then (0 : ℤ) else -(near : ℤ)
  let G := openCornerBox a s lo (fun j => (reach j : ℤ))
  have hLo (j : Fin 3) : -(near : ℤ) ≤ lo j ∧ lo j ≤ 0 := by
    have hn : (0 : ℤ) ≤ near := Int.natCast_nonneg near
    unfold lo
    split <;> omega
  have hInside (j : Fin 3) : openCornerAmbientLo a s ambient j ≤ lo j := by
    by_cases he : openCornerAmbientLo a s ambient j = 0
    · simp [lo, he]
    have hn := hGap j
    simp only [lo, if_neg he]
    cases hs : s j
    · simp [a, openCornerAnchor, openCornerAmbientLo, hs] at he ⊢
      rcases hn.1 with h | h
      · exact (he (by omega)).elim
      · omega
    · simp [a, openCornerAnchor, openCornerAmbientLo, hs] at he ⊢
      rcases hn.2 with h | h
      · exact (he (by omega)).elim
      · omega
  refine ⟨s, G, ?_, ?_, ?_, ?_, ?_⟩
  · intro j
    have hl := (hLo j).2
    have hr := Int.ofNat_lt.mpr (hReach j)
    have he := hSize j
    have h := hNested j
    cases hs : s j <;> simp [G, a, openCornerBox, openCornerAnchor, hs] <;> omega
  · intro j
    have hi := hInside j
    have hh := hHB j
    have hf := hEnd j
    have hn := (hLo j).2
    have hr := Int.natCast_nonneg (reach j)
    cases hs : s j <;> simp [G, a, openCornerBox, openCornerAmbientLo, openCornerAmbientHi, hs] at hi hf ⊢ <;> omega
  · intro j
    cases hs : s j <;> simp [G, lo, a, openCornerBox, openCornerAmbientLo, hs]
  · intro j
    cases hs : s j <;> simp [G, a, openCornerBox, openCornerAmbientHi, hs]
  · intro j
    have hr := Int.ofNat_le.mpr (hRadius j)
    have hn := Int.ofNat_le.mpr hNearRadius
    have hl := hLo j
    have hf := (hNested j).2.1
    cases hs : s j <;> simp [G, a, openCornerAnchor, openCornerBox, hs] <;> omega

end ContinuousRectangleTilings
