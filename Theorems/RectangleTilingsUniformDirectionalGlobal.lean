import Theorems.RectangleTilingsActualBudgetExistence

/-!
# The full global D4 construction from the uniform directional filler

All macro weights, dimensions, actual regulated partitions, routes,
private colors, positive packet unions and continuous selections are
constructed. The terminal filler is the only remaining geometric theorem
assumed. Its modulus is any fixed positive common side multiple.
-/

set_option autoImplicit false
set_option maxHeartbeats 3200000
noncomputable section

namespace ContinuousRectangleTilings

open scoped BigOperators Classical

theorem hasContinuousTiling_four_of_uniformDirectionalFiller
    {P : Finset (Box 4)} {terminal : ℕ}
    (hV : VolumeGCDOne P) (hP : TwoAxisCondition P) (ht : 0 < terminal)
    (hSides : ∀ R ∈ P, ∀ j : Fin 4, (R j : ℕ) ∣ terminal)
    (filler : HasUniformDirectionalFiller P terminal (3 : Fin 4)) : HasContinuousTiling P := by
  obtain ⟨g0, hg0, fill⟩ := filler
  let M := augmentedRoutingPeriod g0 terminal
  have hMpos : 0 < M := Nat.mul_pos hg0 ht
  have hM : ∀ R ∈ P, ∀ j : Fin 4, (R j : ℕ) ∣ M := tile_sides_dvd_augmentedRoutingPeriod g0 hSides
  let a := M * g0 + 1
  have ha : g0 ≤ a := by have h := hMpos; dsimp only [a]; nlinarith
  have haM : Nat.ModEq M a 1 := by
    change (M * g0 + 1) % M = 1 % M
    simp only [Nat.add_mod, Nat.mul_mod_right, Nat.zero_add, Nat.mod_mod]
  obtain ⟨depth, components, collar, Kcompact, Krun, hdepth, hcollar, assemble⟩ :=
    four_dimensional_tiling_of_canonical_regulated_data hV hP terminal g0 a 9 hg0 ht ha haM hM
  let macroA : ℕ+ := ⟨2 * depth + 1, by omega⟩
  let macroB := macroAlternateScale macroA
  obtain ⟨c, hweights⟩ := hV.exists_canonical_macro_weights
  let boxes := fun tag : MacroCoefficientCopy P c => tag.box macroA macroB
  let meshBound := (Finset.univ : Finset (MacroCoefficientCopy P c × Fin 4)).sup (fun ti => (boxes ti.1 ti.2 : ℕ))
  have hmesh (tag : MacroCoefficientCopy P c) (j : Fin 4) : (boxes tag j : ℕ) ≤ meshBound :=
    Finset.le_sup (f := fun ti : MacroCoefficientCopy P c × Fin 4 => (boxes ti.1 ti.2 : ℕ)) (Finset.mem_univ (tag, j))
  have hmacroMin (tag : MacroCoefficientCopy P c) (j : Fin 4) : 2 * depth < (boxes tag j : ℕ) := by
    have hside : 1 ≤ (tag.1.1.val j : ℕ) := (tag.1.1.val j).property
    have hA : (macroA : ℕ) = 2 * depth + 1 := rfl
    have hB : (macroB : ℕ) = 2 * (macroA : ℕ) - 1 := rfl
    change 2 * depth < (macroSideScale macroA macroB (tag.1.2 j) : ℕ) * (tag.1.1.val j : ℕ)
    cases tag.1.2 j <;> simp only [macroSideScale, Bool.false_eq_true, if_false, if_true]
    · nlinarith
    · have hm : (macroA : ℕ) ≤ (macroB : ℕ) := by omega
      nlinarith
  let base := 2 * meshBound + depth
  let width := base + M + depth
  let B0 := max g0 (max (width + 2 * collar) (2 * (a * M)))
  have hB0 : g0 ≤ B0 := le_max_left _ _
  let sourceCount := actualSourceCarrierBound boxes 9 components Kcompact Krun
  obtain ⟨G, L, hG, hL, hfill⟩ := fill (actualCoarseChartBound 4 14 * sourceCount) B0 hB0
  let lowerGap := L + 2 * (meshBound + depth + width) + 1
  obtain ⟨pitch, clearance, gap, hgapLower, budget⟩ :=
    exists_actualSourcePacketBudget 40 terminal g0 a width collar Kcompact Krun
      (actualSourceColorBound boxes 9 components) G B0 lowerGap (by decide) hG
      ((le_max_left _ _).trans (le_max_right _ _)) ((le_max_right _ _).trans (le_max_right _ _))
  obtain ⟨F⟩ := exists_regulatedFaceFamily 4 40 gap
  have hgapScale : gap ≤ 2 * F.scale := by have h := F.gap_lt_width; omega
  have hscale : meshBound ≤ F.scale := by dsimp only [lowerGap] at hgapLower; omega
  have hmarginScale : depth ≤ F.scale := by dsimp only [lowerGap] at hgapLower; omega
  have hwidthScale : width ≤ 3 * F.scale := by dsimp only [lowerGap] at hgapLower; omega
  have hexcl (x : FreeBinaryShift 4) (tag : MacroCoefficientCopy P c) (phase : Offset (boxes tag)) :
      MarkedPlaneExclusion (MacroGridFaceMarked (F.boxAt x) (boxes tag) phase (9 * F.scale) depth) := by
    apply F.macroGridFaceMarked_exclusion x (boxes tag) phase (hmesh tag) (hmacroMin tag)
    · dsimp only [lowerGap] at hgapLower
      omega
    · nlinarith
  have hdiv (tag : MacroCoefficientCopy P c) (j : Fin 4) :
      (tag.1.1.val j : ℤ) ∣ (boxes tag j : ℤ) := by
    change (tag.1.1.val j : ℤ) ∣ ((macroSideScale macroA macroB (tag.1.2 j) * tag.1.1.val j : ℕ+) : ℤ)
    simp only [PNat.mul_coe, Nat.cast_mul]
    exact dvd_mul_left _ _
  have hlarge : L ≤ gap := by dsimp only [lowerGap] at hgapLower; omega
  exact assemble (h0 := depth) (base := base) (width := width) P macroA macroB c (hweights macroA) F hexcl (fun tag => tag.1.1)
    (fun tag j => (show depth ≤ 2 * depth by omega).trans (Nat.le_of_lt (hmacroMin tag j)))
    hmesh (show 2 * meshBound ≤ base by dsimp only [base]; omega) hscale
    le_rfl le_rfl hmarginScale hdiv le_rfl le_rfl le_rfl hwidthScale budget hfill hlarge

end ContinuousRectangleTilings
