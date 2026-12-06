import Theorems.RectangleTilingsInsetPhaseCapGrid

/-! A corner column stays apart from every continuing rod at every normal
height. Each rod retains a guarded transverse coordinate along this corner. -/

set_option autoImplicit false
set_option maxHeartbeats 2700000
noncomputable section

namespace ContinuousRectangleTilings

theorem HalfOpenLatticeBox.capCorner_prism_separated_of_transverseWallGuard
    (A R : HalfOpenLatticeBox 3) (C : HalfOpenLatticeBox 2) (own : Fin 3)
    (mesh : ℕ) (clearance gap : ℤ) (start : ℤ) (height : ℕ)
    (hClear : ((3 * mesh : ℕ) : ℤ) + gap ≤ clearance)
    (hCorner : ∀ j : Fin 2,
      (C.lower j = A.lower j.succ ∨ C.upper j = A.upper j.succ) ∧
      C.upper j - C.lower j < ((3 * mesh : ℕ) : ℤ))
    (hGuard : ∀ j ≠ own,
      A.lower j + clearance ≤ R.lower j ∧ R.upper j + clearance ≤ A.upper j) :
    (tailPrismBox start height C).SeparatedBy R gap := by
  have hAvail : ∀ own : Fin 3, ∃ j : Fin 2, j.succ ≠ own := by decide
  obtain ⟨j, hj⟩ := hAvail own
  have h := hGuard j.succ hj
  have hw := (hCorner j).2
  refine ⟨j.succ, ?_⟩
  change C.upper j + gap ≤ R.lower j.succ ∨ R.upper j.succ + gap ≤ C.lower j
  rcases (hCorner j).1 with hs | hs
  · exact Or.inl (by omega)
  · exact Or.inr (by omega)

theorem HalfOpenLatticeBox.capWallStrip_prism_separated_of_targetNormal
    (A R : HalfOpenLatticeBox 3) (C : HalfOpenLatticeBox 2) (j : Fin 2)
    (mesh : ℕ) (clearance gap : ℤ) (start : ℤ) (height : ℕ)
    (hClear : ((3 * mesh : ℕ) : ℤ) + gap ≤ clearance)
    (hWall : C.lower j = A.lower j.succ ∨ C.upper j = A.upper j.succ)
    (hWidth : C.upper j - C.lower j < ((3 * mesh : ℕ) : ℤ))
    (hGuard : A.lower j.succ + clearance ≤ R.lower j.succ ∧ R.upper j.succ + clearance ≤ A.upper j.succ) :
    (tailPrismBox start height C).SeparatedBy R gap := by
  refine ⟨j.succ, ?_⟩
  change C.upper j + gap ≤ R.lower j.succ ∨ R.upper j.succ + gap ≤ C.lower j
  rcases hWall with hs | hs
  · exact Or.inl (by omega)
  · exact Or.inr (by omega)

end ContinuousRectangleTilings
