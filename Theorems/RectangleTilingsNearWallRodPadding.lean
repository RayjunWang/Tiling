import Theorems.RectangleTilingsFixedMeshStationaryRod
import Theorems.RectangleTilingsFixedMeshRodGridReadback

/-! A long continuing side may have only fixed early clearance at one
wall. Absorb that endpoint into the literal wall, and round only the
late-far endpoint to the selected grid. Added nonempty slabs keep the
early filling cutoff, and the original raw side is never moved.
-/

set_option autoImplicit false
set_option maxHeartbeats 7500000
noncomputable section

namespace ContinuousRectangleTilings

theorem exists_nearWallRod_axisPadding {d : ℕ} (A R : HalfOpenLatticeBox d)
    (j : Fin d) (phase : ℤ) (mesh cutoff : ℕ) (hMesh : 0 < mesh) (hR : R.IsNestedIn A)
    (hLower : R.lower j = A.lower j ∨ (cutoff : ℤ) ≤ R.lower j - A.lower j)
    (hUpper : R.upper j = A.upper j ∨ (cutoff : ℤ) ≤ A.upper j - R.upper j)
    (hFar : ((cutoff + 3 * mesh : ℕ) : ℤ) ≤ R.lower j - A.lower j ∨
      ((cutoff + 3 * mesh : ℕ) : ℤ) ≤ A.upper j - R.upper j) :
    ∃ lo hi : ℤ, let E := R.axisSlab j lo hi
      R.IsNestedIn E ∧ E.IsNestedIn A ∧
      (lo = R.lower j ∨ (cutoff : ℤ) ≤ R.lower j - lo) ∧
      (hi = R.upper j ∨ (cutoff : ℤ) ≤ hi - R.upper j) ∧
      R.lower j - lo < ((cutoff + 3 * mesh : ℕ) : ℤ) ∧
      hi - R.upper j < ((cutoff + 3 * mesh : ℕ) : ℤ) ∧
      lo ∈ wallTrimmedGridCuts (A.lower j) (A.upper j) phase mesh ∧
      hi ∈ wallTrimmedGridCuts (A.lower j) (A.upper j) phase mesh ∧
      (A.lower j < lo ∨ hi < A.upper j) := by
  obtain ⟨l, u, hl, hu, hL, hLb, hU, hUb⟩ :=
    exists_phasePadding_endpoints mesh hMesh phase (R.lower j) (R.upper j) (cutoff + mesh)
  let budget : ℤ := ((cutoff + 3 * mesh : ℕ) : ℤ)
  let lo := if budget ≤ R.lower j - A.lower j then l else A.lower j
  let hi := if budget ≤ A.upper j - R.upper j then u else A.upper j
  have hm := Int.natCast_pos.mpr hMesh
  have hc := Int.natCast_nonneg cutoff
  have hN := hR j
  have hLo : A.lower j ≤ lo ∧ lo ≤ R.lower j ∧
      (lo = R.lower j ∨ (cutoff : ℤ) ≤ R.lower j - lo) ∧
      R.lower j - lo < budget ∧
      lo ∈ wallTrimmedGridCuts (A.lower j) (A.upper j) phase mesh := by
    by_cases hFarL : budget ≤ R.lower j - A.lower j
    · simp only [lo, if_pos hFarL]
      dsimp only [budget] at hFarL ⊢
      push_cast at hFarL hL hLb ⊢
      refine ⟨by omega, by omega, Or.inr (by omega), by omega, ?_⟩
      apply wallTrimmedGridCuts_mem_of_interior _ _ _ _ _ hl <;> omega
    · simp only [lo, if_neg hFarL]
      refine ⟨le_rfl, hN.1, ?_, by dsimp only [budget] at *; omega,
        (wallTrimmedGridCuts_walls _ _ _ _).1⟩
      exact hLower.imp (fun he => he.symm) id
  have hHi : R.upper j ≤ hi ∧ hi ≤ A.upper j ∧
      (hi = R.upper j ∨ (cutoff : ℤ) ≤ hi - R.upper j) ∧
      hi - R.upper j < budget ∧
      hi ∈ wallTrimmedGridCuts (A.lower j) (A.upper j) phase mesh := by
    by_cases hFarU : budget ≤ A.upper j - R.upper j
    · simp only [hi, if_pos hFarU]
      dsimp only [budget] at hFarU ⊢
      push_cast at hFarU hU hUb ⊢
      refine ⟨by omega, by omega, Or.inr (by omega), by omega, ?_⟩
      apply wallTrimmedGridCuts_mem_of_interior _ _ _ _ _ hu <;> omega
    · simp only [hi, if_neg hFarU]
      refine ⟨hN.2.2, le_rfl, hUpper.imp (fun he => he.symm) id, by dsimp only [budget] at *; omega,
        (wallTrimmedGridCuts_walls _ _ _ _).2⟩
  have hNonspan : A.lower j < lo ∨ hi < A.upper j := by
    rcases hFar with hFar | hFar
    · have hFar' : budget ≤ R.lower j - A.lower j := hFar
      rw [show lo = l from if_pos hFar']
      dsimp only [budget] at hFar'
      push_cast at hFar' hLb
      exact Or.inl (by omega)
    · have hFar' : budget ≤ A.upper j - R.upper j := hFar
      rw [show hi = u from if_pos hFar']
      dsimp only [budget] at hFar'
      push_cast at hFar' hUb
      exact Or.inr (by omega)
  refine ⟨lo, hi, ?_, ?_, hLo.2.2.1, hHi.2.2.1, hLo.2.2.2.1, hHi.2.2.2.1,
    hLo.2.2.2.2, hHi.2.2.2.2, hNonspan⟩
  · intro k
    by_cases h : k = j
    · subst k
      simpa only [HalfOpenLatticeBox.axisSlab, Function.update_self] using
        And.intro hLo.2.1 (And.intro hN.2.1 hHi.1)
    · simp only [HalfOpenLatticeBox.axisSlab, Function.update_of_ne h, le_refl, true_and, and_true]
      exact (hR k).2.1
  · intro k
    by_cases h : k = j
    · subst k
      simpa only [HalfOpenLatticeBox.axisSlab, Function.update_self] using
        And.intro hLo.1 (And.intro (hLo.2.1.trans (hN.2.1.trans hHi.1)) hHi.2.1)
    · simpa only [HalfOpenLatticeBox.axisSlab, Function.update_of_ne h] using hR k

end ContinuousRectangleTilings
