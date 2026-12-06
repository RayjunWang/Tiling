import Theorems.RectangleTilingsWholeFingerNormalCuts

/-! Restore whole cap contacts after the actual central normal intervals are enlarged to coarse cuts. -/

set_option autoImplicit false
set_option maxHeartbeats 4000000
noncomputable section

namespace ContinuousRectangleTilings

def coarseWholeFingerRoom {κ : Type} (ambient : HalfOpenLatticeBox 3)
    (physical room : κ → HalfOpenLatticeBox 3) (left right : κ → ℤ) (i : κ) : HalfOpenLatticeBox 3 :=
  (room i).axisSlab 0
    (if (physical i).lower 0 = ambient.lower 0 then ambient.lower 0 else left i)
    (if (physical i).upper 0 = ambient.upper 0 then ambient.upper 0 else right i)

theorem RawWholeFingerGeometry.coarsen_normal_rooms {κ : Type}
    {mesh : ℕ+} {bound capDepth normalPeriod : ℕ} {ambient : HalfOpenLatticeBox 3}
    {physical room : κ → HalfOpenLatticeBox 3} {lo hi phase : ℤ}
    (G : RawWholeFingerGeometry mesh bound capDepth ambient physical room lo hi phase normalPeriod)
    (hNormalLoss : ∀ i, (physical i).lower 0 - (room i).lower 0 < (wholeFingerExpansion mesh capDepth : ℤ) ∧
      (room i).upper 0 - (physical i).upper 0 < (wholeFingerExpansion mesh capDepth : ℤ))
    (hPhysicalWidth : ∀ i, (physical i).upper 0 - (physical i).lower 0 ≤ (bound : ℤ))
    (hLo : ambient.lower 0 ≤ lo) (hHi : hi ≤ ambient.upper 0)
    (left right : κ → ℤ)
    (hLeft : ∀ i, lo ≤ left i ∧ left i ≤ max lo ((room i).lower 0))
    (hRight : ∀ i, min hi ((room i).upper 0) ≤ right i ∧ right i ≤ hi)
    (hWidth : ∀ i, (mesh : ℤ) ≤ right i - left i)
    (hLowerLoss : ∀ i, max lo ((room i).lower 0) - left i ≤ 3 * (mesh : ℤ))
    (hUpperLoss : ∀ i, right i - min hi ((room i).upper 0) ≤ 3 * (mesh : ℤ))
    (hLeftPhase : ∀ i, left i ≡ phase [ZMOD (normalPeriod : ℤ)])
    (hRightPhase : ∀ i, right i ≡ phase [ZMOD (normalPeriod : ℤ)])
    (hStrictLo : ∀ i, (physical i).lower 0 ≠ ambient.lower 0 → lo < left i)
    (hStrictHi : ∀ i, (physical i).upper 0 ≠ ambient.upper 0 → right i < hi) :
    RawWholeFingerGeometry mesh bound capDepth ambient physical
      (coarseWholeFingerRoom ambient physical room left right) lo hi phase normalPeriod ∧
      (∀ i, max lo ((coarseWholeFingerRoom ambient physical room left right i).lower 0) = left i ∧
        min hi ((coarseWholeFingerRoom ambient physical room left right i).upper 0) = right i) := by
  classical
  let newRoom := coarseWholeFingerRoom ambient physical room left right
  have hLowerContact (i) (hc : (physical i).lower 0 = ambient.lower 0) : (room i).lower 0 = ambient.lower 0 := by
    have hh := G.contains i 0
    have hi' := G.inside i 0
    omega
  have hUpperContact (i) (hc : (physical i).upper 0 = ambient.upper 0) : (room i).upper 0 = ambient.upper 0 := by
    have hh := G.contains i 0
    have hi' := G.inside i 0
    omega
  have hOldLo (i) (hn : (physical i).lower 0 ≠ ambient.lower 0) : lo < (room i).lower 0 := by
    have hh := (hLeft i).2
    have hs := hStrictLo i hn
    by_contra! h
    rw [max_eq_left h] at hh
    omega
  have hOldHi (i) (hn : (physical i).upper 0 ≠ ambient.upper 0) : (room i).upper 0 < hi := by
    have hh := (hRight i).1
    have hs := hStrictHi i hn
    by_contra! h
    rw [min_eq_left h] at hh
    omega
  have hLowerEnlarge (i) : (newRoom i).lower 0 ≤ (room i).lower 0 := by
    simp only [newRoom, coarseWholeFingerRoom, HalfOpenLatticeBox.axisSlab, Function.update_self]
    split_ifs with hc
    · exact (hLowerContact i hc).ge
    · simpa only [max_eq_right (hOldLo i hc).le] using (hLeft i).2
  have hUpperEnlarge (i) : (room i).upper 0 ≤ (newRoom i).upper 0 := by
    simp only [newRoom, coarseWholeFingerRoom, HalfOpenLatticeBox.axisSlab, Function.update_self]
    split_ifs with hc
    · exact (hUpperContact i hc).le
    · simpa only [min_eq_right (hOldHi i hc).le] using (hRight i).1
  have hLowerInside (i) : ambient.lower 0 ≤ (newRoom i).lower 0 := by
    simp only [newRoom, coarseWholeFingerRoom, HalfOpenLatticeBox.axisSlab, Function.update_self]
    split_ifs
    · exact le_rfl
    · exact hLo.trans (hLeft i).1
  have hUpperInside (i) : (newRoom i).upper 0 ≤ ambient.upper 0 := by
    simp only [newRoom, coarseWholeFingerRoom, HalfOpenLatticeBox.axisSlab, Function.update_self]
    split_ifs
    · exact le_rfl
    · exact (hRight i).2.trans hHi
  have hClip (i) : max lo ((newRoom i).lower 0) = left i ∧ min hi ((newRoom i).upper 0) = right i := by
    constructor
    · by_cases hc : (physical i).lower 0 = ambient.lower 0
      · have hh := (hLeft i).2
        rw [hLowerContact i hc, max_eq_left hLo] at hh
        have he : left i = lo := le_antisymm hh (hLeft i).1
        simp only [newRoom, coarseWholeFingerRoom, HalfOpenLatticeBox.axisSlab, Function.update_self, if_pos hc,
          max_eq_left hLo, he]
      · simpa only [newRoom, coarseWholeFingerRoom, HalfOpenLatticeBox.axisSlab, Function.update_self, if_neg hc] using
          max_eq_right (hLeft i).1
    · by_cases hc : (physical i).upper 0 = ambient.upper 0
      · have hh := (hRight i).1
        rw [hUpperContact i hc, min_eq_left hHi] at hh
        have he : right i = hi := le_antisymm (hRight i).2 hh
        simp only [newRoom, coarseWholeFingerRoom, HalfOpenLatticeBox.axisSlab, Function.update_self, if_pos hc,
          min_eq_left hHi, he]
      · simpa only [newRoom, coarseWholeFingerRoom, HalfOpenLatticeBox.axisSlab, Function.update_self, if_neg hc] using
          min_eq_right (hRight i).2
  have hLoss (i) : (physical i).lower 0 - (newRoom i).lower 0 ≤
        (wholeFingerExpansion mesh capDepth : ℤ) + 3 * (mesh : ℤ) ∧
      (newRoom i).upper 0 - (physical i).upper 0 ≤ (wholeFingerExpansion mesh capDepth : ℤ) + 3 * (mesh : ℤ) := by
    constructor
    · by_cases hc : (physical i).lower 0 = ambient.lower 0
      · simp only [newRoom, coarseWholeFingerRoom, HalfOpenLatticeBox.axisSlab, Function.update_self, if_pos hc]
        rw [hc, sub_self]
        positivity
      · have hh := hLowerLoss i
        rw [max_eq_right (hOldLo i hc).le] at hh
        have hn := (hNormalLoss i).1
        simp only [newRoom, coarseWholeFingerRoom, HalfOpenLatticeBox.axisSlab, Function.update_self, if_neg hc]
        omega
    · by_cases hc : (physical i).upper 0 = ambient.upper 0
      · simp only [newRoom, coarseWholeFingerRoom, HalfOpenLatticeBox.axisSlab, Function.update_self, if_pos hc]
        rw [hc, sub_self]
        positivity
      · have hh := hUpperLoss i
        rw [min_eq_right (hOldHi i hc).le] at hh
        have hn := (hNormalLoss i).2
        simp only [newRoom, coarseWholeFingerRoom, HalfOpenLatticeBox.axisSlab, Function.update_self, if_neg hc]
        omega
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, hClip⟩
  · intro i j
    by_cases hj : j = 0
    · subst j
      have hh := G.contains i 0
      exact ⟨(hLowerEnlarge i).trans hh.1, hh.2.1, hh.2.2.trans (hUpperEnlarge i)⟩
    · simpa only [newRoom, coarseWholeFingerRoom, HalfOpenLatticeBox.axisSlab, Function.update_of_ne hj] using G.contains i j
  · intro i j
    by_cases hj : j = 0
    · subst j
      have hh := G.inside i 0
      exact ⟨hLowerInside i, (hLowerEnlarge i).trans (hh.2.1.trans (hUpperEnlarge i)), hUpperInside i⟩
    · simpa only [newRoom, coarseWholeFingerRoom, HalfOpenLatticeBox.axisSlab, Function.update_of_ne hj] using G.inside i j
  · intro i j
    by_cases hj : j = 0
    · subst j
      have hh := G.fat i 0
      have hl := hLowerEnlarge i
      have hu := hUpperEnlarge i
      change (mesh : ℤ) ≤ (newRoom i).upper 0 - (newRoom i).lower 0
      omega
    · simpa only [newRoom, coarseWholeFingerRoom, HalfOpenLatticeBox.axisSlab, Function.update_of_ne hj] using G.fat i j
  · intro i j
    by_cases hj : j = 0
    · subst j
      have hh := hPhysicalWidth i
      have hl := hLoss i
      change (newRoom i).upper 0 - (newRoom i).lower 0 ≤ (wholeFingerWidth bound mesh capDepth : ℤ)
      dsimp only [wholeFingerWidth]
      push_cast
      omega
    · simpa only [newRoom, coarseWholeFingerRoom, HalfOpenLatticeBox.axisSlab, Function.update_of_ne hj] using G.width i j
  · intro i j
    by_cases hj : j = 0
    · subst j
      have hh := hLoss i
      change (newRoom i).upper 0 - (physical i).upper 0 ≤ 3 * (wholeFingerExpansion mesh capDepth : ℤ) ∧
        (physical i).lower 0 - (newRoom i).lower 0 ≤ 3 * (wholeFingerExpansion mesh capDepth : ℤ)
      have hDelta : 3 * (mesh : ℤ) ≤ (wholeFingerExpansion mesh capDepth : ℤ) := by
        dsimp only [wholeFingerExpansion]
        push_cast
        omega
      exact ⟨by omega, by omega⟩
    · simpa only [newRoom, coarseWholeFingerRoom, HalfOpenLatticeBox.axisSlab, Function.update_of_ne hj] using G.expansion i j
  · intro i j
    by_cases hj : j = 0
    · subst j
      by_cases hc : (physical i).lower 0 = ambient.lower 0
      · left
        simp only [newRoom, coarseWholeFingerRoom, HalfOpenLatticeBox.axisSlab, Function.update_self, if_pos hc]
        exact ⟨hc, True.intro⟩
      · right
        have hh := (G.lowerClear i 0).resolve_left (by rintro ⟨he, ha⟩; exact hc (he.trans ha))
        have hl := hLowerEnlarge i
        change (mesh : ℤ) ≤ (physical i).lower 0 - (newRoom i).lower 0
        omega
    · simpa only [newRoom, coarseWholeFingerRoom, HalfOpenLatticeBox.axisSlab, Function.update_of_ne hj] using G.lowerClear i j
  · intro i j
    by_cases hj : j = 0
    · subst j
      by_cases hc : (physical i).upper 0 = ambient.upper 0
      · left
        simp only [newRoom, coarseWholeFingerRoom, HalfOpenLatticeBox.axisSlab, Function.update_self, if_pos hc]
        exact ⟨hc, True.intro⟩
      · right
        have hh := (G.upperClear i 0).resolve_left (by rintro ⟨he, ha⟩; exact hc (he.trans ha))
        have hu := hUpperEnlarge i
        change (mesh : ℤ) ≤ (newRoom i).upper 0 - (physical i).upper 0
        omega
    · simpa only [newRoom, coarseWholeFingerRoom, HalfOpenLatticeBox.axisSlab, Function.update_of_ne hj] using G.upperClear i j
  · intro i
    rw [(hClip i).1]
    exact hLeftPhase i
  · intro i
    rw [(hClip i).2]
    exact hRightPhase i
  · intro i
    rw [(hClip i).1, (hClip i).2]
    exact hWidth i
  · intro i
    by_cases hc : (physical i).lower 0 = ambient.lower 0
    · simp only [newRoom, coarseWholeFingerRoom, HalfOpenLatticeBox.axisSlab, Function.update_self, if_pos hc,
        hc, if_true, true_and]
    · have hs := hStrictLo i hc
      simp only [newRoom, coarseWholeFingerRoom, HalfOpenLatticeBox.axisSlab, Function.update_self, if_neg hc, hc,
        false_and, iff_false]
      exact hs.not_gt
  · intro i
    by_cases hc : (physical i).upper 0 = ambient.upper 0
    · simp only [newRoom, coarseWholeFingerRoom, HalfOpenLatticeBox.axisSlab, Function.update_self, if_pos hc,
        hc, if_true, true_and]
    · have hs := hStrictHi i hc
      simp only [newRoom, coarseWholeFingerRoom, HalfOpenLatticeBox.axisSlab, Function.update_self, if_neg hc, hc,
        false_and, iff_false]
      exact hs.not_gt
  · intro i j
    obtain ⟨l, hl, r, hr, hL, hU⟩ := G.lateralEndpoints i j
    refine ⟨l, hl, r, hr, ?_, ?_⟩
    · simpa [newRoom, coarseWholeFingerRoom, HalfOpenLatticeBox.axisSlab, RodPrivateColumns.transverse] using hL
    · simpa [newRoom, coarseWholeFingerRoom, HalfOpenLatticeBox.axisSlab, RodPrivateColumns.transverse] using hU

theorem RawWholeFingerGeometry.exists_coarsened_normal_rooms {κ : Type}
    {mesh : ℕ+} {bound capDepth normalPeriod : ℕ} {ambient : HalfOpenLatticeBox 3}
    {physical room : κ → HalfOpenLatticeBox 3} {lo hi phase : ℤ}
    (G : RawWholeFingerGeometry mesh bound capDepth ambient physical room lo hi phase normalPeriod)
    (hNormalLoss : ∀ i, (physical i).lower 0 - (room i).lower 0 < (wholeFingerExpansion mesh capDepth : ℤ) ∧
      (room i).upper 0 - (physical i).upper 0 < (wholeFingerExpansion mesh capDepth : ℤ))
    (hPhysicalWidth : ∀ i, (physical i).upper 0 - (physical i).lower 0 ≤ (bound : ℤ))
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
    ∃ (newRoom : κ → HalfOpenLatticeBox 3) (lower upper : κ → ℕ),
      RawWholeFingerGeometry mesh bound capDepth ambient physical newRoom lo hi phase normalPeriod ∧
      (∀ i, (physical i).lower 0 ≠ ambient.lower 0 → lo < (newRoom i).lower 0) ∧
      (∀ i, (physical i).upper 0 ≠ ambient.upper 0 → (newRoom i).upper 0 < hi) ∧
      ∀ i, lower i ≤ (hi - lo).toNat / (mesh : ℕ) ∧ upper i ≤ (hi - lo).toNat / (mesh : ℕ) ∧
        max lo ((newRoom i).lower 0) = regularIntervalCut lo (hi - lo).toNat mesh (lower i) ∧
        min hi ((newRoom i).upper 0) = regularIntervalCut lo (hi - lo).toNat mesh (upper i) := by
  classical
  obtain ⟨lower, upper, hInfo⟩ := G.exists_coarse_normal_cuts hNormalLoss hLo hHi hCapLo hCapHi
    hLower hUpper hPeriod hLoPhase hHiPhase
  let left (i) := regularIntervalCut lo (hi - lo).toNat mesh (lower i)
  let right (i) := regularIntervalCut lo (hi - lo).toNat mesh (upper i)
  have hL (i) : lo ≤ left i ∧ left i ≤ max lo ((room i).lower 0) := by
    obtain ⟨_, _, hAL, hLA, _⟩ := hInfo i
    exact ⟨hAL, hLA⟩
  have hR (i) : min hi ((room i).upper 0) ≤ right i ∧ right i ≤ hi := by
    obtain ⟨_, _, _, _, hBR, hRH, _⟩ := hInfo i
    exact ⟨hBR, hRH⟩
  have hW (i) : (mesh : ℤ) ≤ right i - left i := by
    obtain ⟨_, _, _, _, _, _, hW, _⟩ := hInfo i
    exact hW
  have hPL (i) : max lo ((room i).lower 0) - left i ≤ 3 * (mesh : ℤ) := by
    obtain ⟨_, _, _, _, _, _, _, hPL, _⟩ := hInfo i
    exact hPL
  have hPU (i) : right i - min hi ((room i).upper 0) ≤ 3 * (mesh : ℤ) := by
    obtain ⟨_, _, _, _, _, _, _, _, hPU, _⟩ := hInfo i
    exact hPU
  have hLP (i) : left i ≡ phase [ZMOD (normalPeriod : ℤ)] := by
    obtain ⟨_, _, _, _, _, _, _, _, _, hLP, _⟩ := hInfo i
    exact hLP
  have hRP (i) : right i ≡ phase [ZMOD (normalPeriod : ℤ)] := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, hRP, _⟩ := hInfo i
    exact hRP
  have hSL (i) : (physical i).lower 0 ≠ ambient.lower 0 → lo < left i := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hSL, _⟩ := hInfo i
    exact hSL
  have hSU (i) : (physical i).upper 0 ≠ ambient.upper 0 → right i < hi := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, hSU⟩ := hInfo i
    exact hSU
  obtain ⟨hNew, hClip⟩ := G.coarsen_normal_rooms hNormalLoss hPhysicalWidth hLo hHi left right
    hL hR hW hPL hPU hLP hRP hSL hSU
  refine ⟨coarseWholeFingerRoom ambient physical room left right, lower, upper, hNew, ?_, ?_, ?_⟩
  · intro i hn
    simpa only [coarseWholeFingerRoom, HalfOpenLatticeBox.axisSlab, Function.update_self, if_neg hn] using hSL i hn
  · intro i hn
    simpa only [coarseWholeFingerRoom, HalfOpenLatticeBox.axisSlab, Function.update_self, if_neg hn] using hSU i hn
  · intro i
    exact ⟨(hInfo i).1, (hInfo i).2.1, (hClip i).1, (hClip i).2⟩

end ContinuousRectangleTilings
