import Theorems.RectangleTilingsFixedMeshRodGridReadback
import Theorems.RectangleTilingsForeignPaddingSeparation

/-! The native enclosures use the actual common phase without
altering their already chosen normal interval. -/

set_option autoImplicit false
set_option maxHeartbeats 4500000
noncomputable section

namespace ContinuousRectangleTilings

theorem HalfOpenLatticeBox.exists_nativeLateralPhaseEnclosure {d : ℕ}
    (A R : HalfOpenLatticeBox d) (axis : Fin d) (phase : Site d) (mesh pad : ℕ)
    (hMesh : 0 < mesh) (hPad : mesh ≤ pad) (hR : R.IsNestedIn A)
    (hWalls : ∀ j ≠ axis,
      (R.lower j = A.lower j ∨ ((pad + 2 * mesh : ℕ) : ℤ) ≤ R.lower j - A.lower j) ∧
      (R.upper j = A.upper j ∨ ((pad + 2 * mesh : ℕ) : ℤ) ≤ A.upper j - R.upper j)) :
    ∃ E : HalfOpenLatticeBox d,
      R.IsNestedIn E ∧ E.IsNestedIn A ∧
      (E.lower axis = R.lower axis ∧ E.upper axis = R.upper axis) ∧
      (∀ j, R.lower j - E.lower j < ((pad + mesh : ℕ) : ℤ) ∧
        E.upper j - R.upper j < ((pad + mesh : ℕ) : ℤ)) ∧
      (∀ j ≠ axis,
        (E.lower j = R.lower j ∨ (pad : ℤ) ≤ R.lower j - E.lower j) ∧
        (E.upper j = R.upper j ∨ (pad : ℤ) ≤ E.upper j - R.upper j)) ∧
      (∀ j ≠ axis, E.lower j ∈ wallTrimmedGridCuts (A.lower j) (A.upper j) (phase j) mesh ∧
        E.upper j ∈ wallTrimmedGridCuts (A.lower j) (A.upper j) (phase j) mesh) ∧
      (∀ j ≠ axis, (E.lower j = A.lower j ↔ R.lower j = A.lower j) ∧
        (E.upper j = A.upper j ↔ R.upper j = A.upper j)) := by
  classical
  let cuts (j : Fin d) := wallTrimmedGridCuts (A.lower j) (A.upper j) (phase j) mesh
  have hMP : (0 : ℤ) < mesh := Int.natCast_pos.mpr hMesh
  have hPZ : (mesh : ℤ) ≤ pad := Int.ofNat_le.mpr hPad
  have hPos : (0 : ℤ) < ((pad + mesh : ℕ) : ℤ) := by push_cast; omega
  have coordinate (j : Fin d) : ∃ lo hi : ℤ,
      A.lower j ≤ lo ∧ lo ≤ R.lower j ∧ R.upper j ≤ hi ∧ hi ≤ A.upper j ∧
      (j = axis → lo = R.lower j ∧ hi = R.upper j) ∧
      R.lower j - lo < ((pad + mesh : ℕ) : ℤ) ∧ hi - R.upper j < ((pad + mesh : ℕ) : ℤ) ∧
      (j ≠ axis → (lo = R.lower j ∨ (pad : ℤ) ≤ R.lower j - lo) ∧
        (hi = R.upper j ∨ (pad : ℤ) ≤ hi - R.upper j) ∧ lo ∈ cuts j ∧ hi ∈ cuts j ∧
        (lo = A.lower j ↔ R.lower j = A.lower j) ∧ (hi = A.upper j ↔ R.upper j = A.upper j)) := by
    by_cases hj : j = axis
    · exact ⟨R.lower j, R.upper j, (hR j).1, le_rfl, le_rfl, (hR j).2.2, fun _ => ⟨rfl, rfl⟩,
        by simpa only [sub_self] using hPos, by simpa only [sub_self] using hPos, fun h => (h hj).elim⟩
    · obtain ⟨hlo, hhi⟩ := hWalls j hj
      -- The final two components are the exact wall-or-interior cut descriptions.
      obtain ⟨u, v, hInner, hOuter, ha, hb, hGrowA, hGrowB, hLeft, hRight⟩ :=
        exists_fixedMeshRod_axisPadding A R j (phase j) mesh pad hMesh hR hlo hhi
      have hI := hInner j
      have hE := hOuter j
      simp only [HalfOpenLatticeBox.axisSlab, Function.update_self] at hI hE
      have left : u ∈ cuts j ∧ (u = A.lower j ↔ R.lower j = A.lower j) := by
        by_cases h : R.lower j = A.lower j
        · rw [if_pos h] at hLeft
          exact ⟨hLeft.symm ▸ (wallTrimmedGridCuts_walls _ _ _ _).1, by simp only [hLeft, h]⟩
        · rw [if_neg h] at hLeft
          exact ⟨wallTrimmedGridCuts_mem_of_interior _ _ _ _ _ hLeft.1 hLeft.2.1 (hPZ.trans hLeft.2.2),
            iff_of_false (by have hh := hLeft.2.1; omega) h⟩
      have right : v ∈ cuts j ∧ (v = A.upper j ↔ R.upper j = A.upper j) := by
        by_cases h : R.upper j = A.upper j
        · rw [if_pos h] at hRight
          exact ⟨hRight.symm ▸ (wallTrimmedGridCuts_walls _ _ _ _).2, by simp only [hRight, h]⟩
        · rw [if_neg h] at hRight
          exact ⟨wallTrimmedGridCuts_mem_of_interior _ _ _ _ _ hRight.1 (hPZ.trans hRight.2.2) hRight.2.1,
            iff_of_false (by have hh := hRight.2.1; omega) h⟩
      exact ⟨u, v, hE.1, hI.1, hI.2.2, hE.2.2, fun h => (hj h).elim, hGrowA, hGrowB,
        fun _ => ⟨ha, hb, left.1, right.1, left.2, right.2⟩⟩
  choose lo hi hAL hRL hRU hAU hNormal hGrowthL hGrowthU hCut using coordinate
  let E : HalfOpenLatticeBox d := ⟨lo, hi⟩
  refine ⟨E, fun j => ⟨hRL j, (hR j).2.1, hRU j⟩,
    fun j => ⟨hAL j, (hRL j).trans ((hR j).2.1.trans (hRU j)), hAU j⟩,
    hNormal axis rfl, (fun j => ⟨hGrowthL j, hGrowthU j⟩), ?_, ?_, ?_⟩
  · exact fun j hj => ⟨(hCut j hj).1, (hCut j hj).2.1⟩
  · exact fun j hj => ⟨(hCut j hj).2.2.1, (hCut j hj).2.2.2.1⟩
  · exact fun j hj => (hCut j hj).2.2.2.2

end ContinuousRectangleTilings
