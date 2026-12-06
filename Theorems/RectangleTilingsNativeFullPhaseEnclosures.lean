import Theorems.RectangleTilingsNativeLateralPhaseEnclosures

/-! The full native enclosure uses the common lateral phase, retains its
normal endpoints and gives each interior face its actual specified pad. -/

set_option autoImplicit false
set_option maxHeartbeats 2800000
noncomputable section

namespace ContinuousRectangleTilings

theorem HalfOpenLatticeBox.exists_nativeFullPhaseEnclosure (A R : HalfOpenLatticeBox 3)
    (phase : Site 3) (mesh pad rim : ℕ) (hMesh : 0 < mesh) (hPad : mesh ≤ pad) (hRim : 2 * mesh ≤ rim)
    (hR : R.IsNestedIn A)
    (hNonspan : ∀ j ≠ (0 : Fin 3), R.lower j ≠ A.lower j ∨ R.upper j ≠ A.upper j)
    (hWalls : ∀ j ≠ (0 : Fin 3),
      (R.lower j = A.lower j ∨ ((pad + mesh + rim : ℕ) : ℤ) ≤ R.lower j - A.lower j) ∧
      (R.upper j = A.upper j ∨ ((pad + mesh + rim : ℕ) : ℤ) ≤ A.upper j - R.upper j)) :
    ∃ E : HalfOpenLatticeBox 3, ∃ outerCorner : Fin 2 → Bool,
      R.IsNestedIn E ∧ E.IsNestedIn A ∧
      E.lower 0 = R.lower 0 ∧ E.upper 0 = R.upper 0 ∧
      (∀ j, R.lower j - E.lower j < ((pad + mesh : ℕ) : ℤ) ∧
        E.upper j - R.upper j < ((pad + mesh : ℕ) : ℤ)) ∧
      (∀ j : Fin 2, let k := Fin.succ j
        (if R.lower k = A.lower k then E.lower k = R.lower k else (pad : ℤ) ≤ R.lower k - E.lower k) ∧
        (if R.upper k = A.upper k then E.upper k = R.upper k else (pad : ℤ) ≤ E.upper k - R.upper k) ∧
        (E.lower k = A.lower k ∨ (rim : ℤ) ≤ E.lower k - A.lower k) ∧
        (E.upper k = A.upper k ∨ (rim : ℤ) ≤ A.upper k - E.upper k) ∧
        E.lower k ∈ wallTrimmedGridCuts (A.lower k) (A.upper k) (phase k) mesh ∧
        E.upper k ∈ wallTrimmedGridCuts (A.lower k) (A.upper k) (phase k) mesh ∧
        (if outerCorner j then E.lower k + (pad : ℤ) ≤ R.lower k
          else R.upper k + (pad : ℤ) ≤ E.upper k) ∧
        R.upper k - R.lower k + (pad : ℤ) ≤ E.upper k - E.lower k) := by
  classical
  have hm : (0 : ℤ) < mesh := Int.natCast_pos.mpr hMesh
  have hpr : (mesh : ℤ) ≤ pad := Int.ofNat_le.mpr hPad
  have hr : ((2 * mesh : ℕ) : ℤ) ≤ rim := Int.ofNat_le.mpr hRim
  have hRimMesh : (mesh : ℤ) ≤ rim := by push_cast at hr; omega
  have hZero : (0 : ℤ) < ((pad + mesh : ℕ) : ℤ) := by push_cast; omega
  have pick (j : Fin 2) :
      ∃ lo hi : ℤ, let k := j.succ
      A.lower k ≤ lo ∧ lo ≤ R.lower k ∧ R.upper k ≤ hi ∧ hi ≤ A.upper k ∧
      R.lower k - lo < ((pad + mesh : ℕ) : ℤ) ∧ hi - R.upper k < ((pad + mesh : ℕ) : ℤ) ∧
      (if R.lower k = A.lower k then lo = R.lower k else (pad : ℤ) ≤ R.lower k - lo) ∧
      (if R.upper k = A.upper k then hi = R.upper k else (pad : ℤ) ≤ hi - R.upper k) ∧
      (lo = A.lower k ∨ (rim : ℤ) ≤ lo - A.lower k) ∧
      (hi = A.upper k ∨ (rim : ℤ) ≤ A.upper k - hi) ∧
      lo ∈ wallTrimmedGridCuts (A.lower k) (A.upper k) (phase k) mesh ∧
      hi ∈ wallTrimmedGridCuts (A.lower k) (A.upper k) (phase k) mesh := by
    let k := j.succ
    obtain ⟨l, u, hl, hu, hL, hLmax, hU, hUmax⟩ :=
      exists_phasePadding_endpoints mesh hMesh (phase k) (R.lower k) (R.upper k) pad
    let lo := if R.lower k = A.lower k then R.lower k else l
    let hi := if R.upper k = A.upper k then R.upper k else u
    have hW := hR k
    have hWalls' := hWalls k j.succ_ne_zero
    have hLo :
        A.lower k ≤ lo ∧ lo ≤ R.lower k ∧ R.lower k - lo < ((pad + mesh : ℕ) : ℤ) ∧
        (if R.lower k = A.lower k then lo = R.lower k else (pad : ℤ) ≤ R.lower k - lo) ∧
        (lo = A.lower k ∨ (rim : ℤ) ≤ lo - A.lower k) ∧
        lo ∈ wallTrimmedGridCuts (A.lower k) (A.upper k) (phase k) mesh := by
      by_cases he : R.lower k = A.lower k
      · refine ⟨by omega, by simp [lo, he], by simpa [lo, he] using hZero, by simp [lo, he],
          Or.inl (by simp [lo, he]), ?_⟩
        simpa only [lo, if_pos he, he] using (wallTrimmedGridCuts_walls (A.lower k) (A.upper k) (phase k) mesh).1
      · have hw := hWalls'.1.resolve_left he
        have hDist : (rim : ℤ) ≤ l - A.lower k := by push_cast at hw; omega
        simp only [lo, if_neg he]
        refine ⟨by omega, by omega, by push_cast; omega, by omega, Or.inr hDist, ?_⟩
        exact wallTrimmedGridCuts_mem_of_interior _ _ _ _ _ hl (hRimMesh.trans hDist) (by omega)
    have hHi :
        R.upper k ≤ hi ∧ hi ≤ A.upper k ∧ hi - R.upper k < ((pad + mesh : ℕ) : ℤ) ∧
        (if R.upper k = A.upper k then hi = R.upper k else (pad : ℤ) ≤ hi - R.upper k) ∧
        (hi = A.upper k ∨ (rim : ℤ) ≤ A.upper k - hi) ∧
        hi ∈ wallTrimmedGridCuts (A.lower k) (A.upper k) (phase k) mesh := by
      by_cases he : R.upper k = A.upper k
      · refine ⟨by simp [hi, he], by omega, by simpa [hi, he] using hZero, by simp [hi, he],
          Or.inl (by simp [hi, he]), ?_⟩
        simpa only [hi, if_pos he, he] using (wallTrimmedGridCuts_walls (A.lower k) (A.upper k) (phase k) mesh).2
      · have hw := hWalls'.2.resolve_left he
        have hDist : (rim : ℤ) ≤ A.upper k - u := by push_cast at hw; omega
        simp only [hi, if_neg he]
        refine ⟨by omega, by omega, by push_cast; omega, by omega, Or.inr hDist, ?_⟩
        exact wallTrimmedGridCuts_mem_of_interior _ _ _ _ _ hu (by omega) (hRimMesh.trans hDist)
    exact ⟨lo, hi, hLo.1, hLo.2.1, hHi.1, hHi.2.1, hLo.2.2.1, hHi.2.2.1, hLo.2.2.2.1,
      hHi.2.2.2.1, hLo.2.2.2.2.1, hHi.2.2.2.2.1, hLo.2.2.2.2.2, hHi.2.2.2.2.2⟩
  choose lo hi hAL hL hU hAU hGrowL hGrowU hLL hUU hRL hRU hCutL hCutU using pick
  let E : HalfOpenLatticeBox 3 := ⟨Fin.cons (R.lower 0) lo, Fin.cons (R.upper 0) hi⟩
  let C : Fin 2 → Bool := fun j => decide (R.lower j.succ ≠ A.lower j.succ)
  refine ⟨E, C, ?_, ?_, rfl, rfl, ?_, ?_⟩
  · intro j
    exact Fin.cases ⟨le_rfl, (hR 0).2.1, le_rfl⟩ (fun k => ⟨hL k, (hR k.succ).2.1, hU k⟩) j
  · intro j
    exact Fin.cases (hR 0) (fun k => ⟨hAL k, (hL k).trans ((hR k.succ).2.1.trans (hU k)), hAU k⟩) j
  · intro j
    exact Fin.cases (by simpa only [E, Fin.cons_zero, sub_self] using And.intro hZero hZero)
      (fun k => ⟨hGrowL k, hGrowU k⟩) j
  · intro j k
    obtain ⟨hc, hw⟩ : (if C j then lo j + (pad : ℤ) ≤ R.lower k else R.upper k + (pad : ℤ) ≤ hi j) ∧
        R.upper k - R.lower k + (pad : ℤ) ≤ hi j - lo j := by
      have hl := hL j
      have hu := hU j
      by_cases he : R.lower k = A.lower k
      · have hne : R.upper k ≠ A.upper k := (hNonspan k j.succ_ne_zero).resolve_left (not_not_intro he)
        have hg := hUU j
        change (if R.upper k = A.upper k then hi j = R.upper k else _) at hg
        simp only [if_neg hne] at hg
        have hC : C j = false := by simp [C, k, he]
        simp only [hC, Bool.false_eq_true, if_false]
        dsimp only [k] at hg ⊢
        omega
      · have hg := hLL j
        change (if R.lower k = A.lower k then lo j = R.lower k else _) at hg
        simp only [if_neg he] at hg
        have hC : C j = true := by simp [C, k, he]
        simp only [hC, if_true]
        dsimp only [k] at hg ⊢
        omega
    exact ⟨hLL j, hUU j, hRL j, hRU j, hCutL j, hCutU j, hc, hw⟩

end ContinuousRectangleTilings

