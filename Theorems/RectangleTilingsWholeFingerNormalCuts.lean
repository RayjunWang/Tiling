import Theorems.RectangleTilingsStrictWholeFingerBounds
import Theorems.RectangleTilingsPhaseRegularIntervalEnclosure

/-! Actual whole fingers admit late normal grid cuts without a late normal ambient congruence. -/

set_option autoImplicit false
set_option maxHeartbeats 2400000
noncomputable section

namespace ContinuousRectangleTilings

theorem RawWholeFingerGeometry.exists_coarse_normal_cuts {κ : Type}
    {mesh : ℕ+} {bound capDepth normalPeriod : ℕ} {ambient : HalfOpenLatticeBox 3}
    {physical room : κ → HalfOpenLatticeBox 3} {lo hi phase : ℤ}
    (G : RawWholeFingerGeometry mesh bound capDepth ambient physical room lo hi phase normalPeriod)
    (hNormalLoss : ∀ i, (physical i).lower 0 - (room i).lower 0 < (wholeFingerExpansion mesh capDepth : ℤ) ∧
      (room i).upper 0 - (physical i).upper 0 < (wholeFingerExpansion mesh capDepth : ℤ))
    (hLo : ambient.lower 0 ≤ lo) (hHi : hi ≤ ambient.upper 0)
    (hCapLo : lo - ambient.lower 0 ≤ (capDepth : ℤ))
    (hCapHi : ambient.upper 0 - hi ≤ (capDepth : ℤ))
    (hLower : ∀ i, (physical i).lower 0 = ambient.lower 0 ∨
      ((2 * capDepth + 10 * (mesh : ℕ) : ℕ) : ℤ) ≤ (physical i).lower 0 - ambient.lower 0)
    (hUpper : ∀ i, (physical i).upper 0 = ambient.upper 0 ∨
      ((2 * capDepth + 10 * (mesh : ℕ) : ℕ) : ℤ) ≤ ambient.upper 0 - (physical i).upper 0)
    (hPeriod : normalPeriod ∣ (mesh : ℕ))
    (hLoPhase : lo ≡ phase [ZMOD (normalPeriod : ℤ)])
    (hHiPhase : hi ≡ phase [ZMOD (normalPeriod : ℤ)]) :
    ∃ lower upper : κ → ℕ, ∀ i,
      lower i ≤ (hi - lo).toNat / (mesh : ℕ) ∧ upper i ≤ (hi - lo).toNat / (mesh : ℕ) ∧
      let left := regularIntervalCut lo (hi - lo).toNat mesh (lower i)
      let right := regularIntervalCut lo (hi - lo).toNat mesh (upper i)
      lo ≤ left ∧ left ≤ max lo ((room i).lower 0) ∧ min hi ((room i).upper 0) ≤ right ∧ right ≤ hi ∧
      (mesh : ℤ) ≤ right - left ∧
      max lo ((room i).lower 0) - left ≤ 3 * (mesh : ℤ) ∧
      right - min hi ((room i).upper 0) ≤ 3 * (mesh : ℤ) ∧
      left ≡ phase [ZMOD (normalPeriod : ℤ)] ∧ right ≡ phase [ZMOD (normalPeriod : ℤ)] ∧
      ((physical i).lower 0 ≠ ambient.lower 0 → lo < left) ∧
      ((physical i).upper 0 ≠ ambient.upper 0 → right < hi) := by
  classical
  have hLocal (i : κ) : ∃ l r : ℕ, l ≤ (hi - lo).toNat / (mesh : ℕ) ∧ r ≤ (hi - lo).toNat / (mesh : ℕ) ∧
      let left := regularIntervalCut lo (hi - lo).toNat mesh l
      let right := regularIntervalCut lo (hi - lo).toNat mesh r
      lo ≤ left ∧ left ≤ max lo ((room i).lower 0) ∧ min hi ((room i).upper 0) ≤ right ∧ right ≤ hi ∧
      (mesh : ℤ) ≤ right - left ∧
      max lo ((room i).lower 0) - left ≤ 3 * (mesh : ℤ) ∧
      right - min hi ((room i).upper 0) ≤ 3 * (mesh : ℤ) ∧
      left ≡ phase [ZMOD (normalPeriod : ℤ)] ∧ right ≡ phase [ZMOD (normalPeriod : ℤ)] ∧
      ((physical i).lower 0 ≠ ambient.lower 0 → lo < left) ∧
      ((physical i).upper 0 ≠ ambient.upper 0 → right < hi) := by
    have hPositive : (0 : ℤ) < mesh := Int.natCast_pos.mpr mesh.pos
    have hDepth := G.innerDepth i
    have hLowerGap : (physical i).lower 0 ≠ ambient.lower 0 →
        4 * (mesh : ℤ) ≤ max lo ((room i).lower 0) - lo := by
      intro hn
      have hh := (hLower i).resolve_left hn
      have hl := (hNormalLoss i).1
      have hm := le_max_right lo ((room i).lower 0)
      dsimp [wholeFingerExpansion] at hl
      push_cast at hh hl
      omega
    have hUpperGap : (physical i).upper 0 ≠ ambient.upper 0 →
        4 * (mesh : ℤ) ≤ hi - min hi ((room i).upper 0) := by
      intro hn
      have hh := (hUpper i).resolve_left hn
      have hu := (hNormalLoss i).2
      have hm := min_le_right hi ((room i).upper 0)
      dsimp [wholeFingerExpansion] at hu
      push_cast at hh hu
      omega
    have hContactLower : (physical i).lower 0 = ambient.lower 0 → max lo ((room i).lower 0) = lo := by
      intro hc
      have hIn := G.inside i 0
      have hContains := G.contains i 0
      exact max_eq_left (by omega)
    have hContactUpper : (physical i).upper 0 = ambient.upper 0 → min hi ((room i).upper 0) = hi := by
      intro hc
      have hIn := G.inside i 0
      have hContains := G.contains i 0
      exact min_eq_left (by omega)
    obtain ⟨l, r, hl, hr, hBounds⟩ := exists_phaseRegularIntervalEnclosure lo hi
      (max lo ((room i).lower 0)) (min hi ((room i).upper 0)) mesh normalPeriod mesh.pos
      ⟨le_max_left _ _, by omega, min_le_left _ _⟩ hDepth
      (by
        by_cases hc : (physical i).lower 0 = ambient.lower 0
        · exact Or.inl (hContactLower hc)
        · exact Or.inr (by have hh := hLowerGap hc; omega))
      (by
        by_cases hc : (physical i).upper 0 = ambient.upper 0
        · exact Or.inl (hContactUpper hc)
        · exact Or.inr (by have hh := hUpperGap hc; omega))
      hPeriod (hHiPhase.trans hLoPhase.symm)
    obtain ⟨hAL, hLA, hBR, hRH, hW, hPL, hPU, hLP, hRP, hSL, hSU⟩ := hBounds
    exact ⟨l, r, hl, hr, hAL, hLA, hBR, hRH, hW, hPL, hPU,
      hLP.trans hLoPhase, hRP.trans hLoPhase,
      fun hn => hSL (hLowerGap hn), fun hn => hSU (hUpperGap hn)⟩
  choose lower upper hL hU hData using hLocal
  exact ⟨lower, upper, fun i => ⟨hL i, hU i, hData i⟩⟩

end ContinuousRectangleTilings
