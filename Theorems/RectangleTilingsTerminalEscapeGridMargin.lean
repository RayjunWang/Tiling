import Theorems.RectangleTilingsTerminalEscapes

/-! Spare one forbidden-column count to keep the native escape below the final partial grid cell. -/

set_option autoImplicit false
set_option maxHeartbeats 2400000
noncomputable section

namespace ContinuousRectangleTilings.TerminalEscapes

open SparseDetours

theorem exists_escape_with_upper_period_margin {ι : Type} (I : Finset ι) (O : ι → HalfOpenLatticeBox 2)
    (P M width a g : ℕ) (hM : 0 < M) (hP : 0 < P) (hCard : I.card ≤ P - 1)
    (hWidth : ∀ i ∈ I, (O i).upper 1 - (O i).lower 1 ≤ (width : ℤ))
    (T B : HalfOpenLatticeBox 2) (q : Site 2)
    (hT : T.IsNestedIn B) (hFat : ∀ j, (a : ℤ) ≤ T.upper j - T.lower j)
    (hQ : ∀ j, B.lower j ≤ q j ∧ q j + (a : ℤ) ≤ B.upper j)
    (hRoom : 2 * reach P M width a g + a ≤ B.upper 1 - B.lower 1)
    (hSource : ∀ i ∈ I, T.upper 0 + (g : ℤ) ≤ (O i).lower 0 ∨
      (O i).upper 0 + (g : ℤ) ≤ T.lower 0)
    (hTarget : ∀ i ∈ I, corridorClear a g (O i) 0 (q 0)) :
    ∃ y : ℤ, |y - T.lower 1| ≤ reach P M width a g ∧
      Int.ModEq (M : ℤ) y (T.lower 1) ∧
      (∀ k j, B.lower j ≤ (piece a T q y k).lower j ∧ (piece a T q y k).upper j ≤ B.upper j) ∧
      (∀ k j, (a : ℤ) ≤ (piece a T q y k).upper j - (piece a T q y k).lower j) ∧
      (∀ k i, i ∈ I → (piece a T q y k).SeparatedBy (O i) g) ∧
      T.finsetCells ⊆ (piece a T q y 0).finsetCells ∧
      (square a q).finsetCells ⊆ (piece a T q y 2).finsetCells ∧
      (∀ k, (piece a T q y k).lower 1 ≤ y ∧ y + a ≤ (piece a T q y k).upper 1) ∧
      y + (a : ℤ) + M ≤ B.upper 1 := by
  have hStride : (M : ℤ) ≤ stride M width a g := by
    have hh := (roundUpMultiple_spec hM (((width + a + 2 * g + 2 * M : ℕ) : ℤ))).2.1
    change ((width + a + 2 * g + 2 * M : ℕ) : ℤ) ≤ stride M width a g at hh
    push_cast at hh
    omega
  have hReach : reach P M width a g = reach (P - 1) M width a g + stride M width a g := by
    have he : (P : ℤ) = ((P - 1 : ℕ) : ℤ) + 1 := by exact_mod_cast (by omega : P = P - 1 + 1)
    simp only [reach]
    rw [he]
    ring
  have hNonneg : 0 ≤ reach (P - 1) M width a g := reach_nonneg _ _ _ _ _ hM
  have hMpos : (0 : ℤ) < M := Int.natCast_pos.mpr hM
  let upper := B.upper 1 - (a : ℤ) - M
  let anchor := if T.lower 1 ≤ upper then T.lower 1 else T.lower 1 - M
  have hSourceAnchor : B.lower 1 ≤ T.lower 1 ∧ T.lower 1 ≤ B.upper 1 - (a : ℤ) := by
    have hn := hT 1
    have hf := hFat 1
    omega
  have hAnchor : B.lower 1 ≤ anchor ∧ anchor ≤ upper := by
    dsimp only [anchor]
    split_ifs with hh
    · exact ⟨hSourceAnchor.1, hh⟩
    · dsimp only [upper] at hh ⊢
      rw [hReach] at hRoom
      exact ⟨by omega, by omega⟩
  have hAnchorNear : |anchor - T.lower 1| ≤ (M : ℤ) := by
    dsimp only [anchor]
    split_ifs
    · rw [sub_self, abs_zero]
      exact hMpos.le
    · have he : T.lower 1 - (M : ℤ) - T.lower 1 = -(M : ℤ) := by ring
      rw [he, abs_neg, abs_of_nonneg hMpos.le]
  have hAnchorPhase : anchor ≡ T.lower 1 [ZMOD (M : ℤ)] := by
    dsimp only [anchor]
    split_ifs
    · exact Int.ModEq.refl _
    · have hp : (M : ℤ) ≡ 0 [ZMOD (M : ℤ)] := Int.modEq_zero_iff_dvd.mpr (dvd_refl _)
      simpa only [sub_zero] using (Int.ModEq.refl (T.lower 1)).sub hp
  have hLookupRoom : 2 * reach (P - 1) M width a g ≤ upper - B.lower 1 := by
    dsimp only [upper]
    rw [hReach] at hRoom
    omega
  obtain ⟨y, hyl, hyu, hNear, hPhase, hClear⟩ := exists_corridor_near I O (P - 1) M width a g hM 1
    hCard hWidth (B.lower 1) upper anchor hAnchor hLookupRoom
  have hNearOriginal : |y - T.lower 1| ≤ reach P M width a g := by
    have hh := abs_sub_le y anchor (T.lower 1)
    rw [hReach]
    omega
  have hUpper : y + (a : ℤ) + M ≤ B.upper 1 := by dsimp only [upper] at hyu; omega
  exact ⟨y, hNearOriginal, hPhase.trans hAnchorPhase,
    pieces_inside a T B q y hT hQ ⟨hyl, by omega⟩, pieces_fat a T q y hFat,
    pieces_separated I O a g T q y hSource hTarget hClear, source_mem a T y, target_mem a T q y,
    common_band a T q y, hUpper⟩

end ContinuousRectangleTilings.TerminalEscapes
