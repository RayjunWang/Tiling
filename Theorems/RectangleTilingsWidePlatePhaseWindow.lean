import Theorems.RectangleTilingsAlignedProjectedContinuingFamily
import Theorems.RectangleTilingsForeignMovieClips

/-! A wide carrier meets a near-full phase window. Literal wall gaps
before the bounded outer caps give the real padding and clipped widths. -/

set_option autoImplicit false
set_option maxHeartbeats 2900000
noncomputable section

namespace ContinuousRectangleTilings

theorem HalfOpenLatticeBox.prealign_phaseWindow {d : ℕ}
    (A B : HalfOpenLatticeBox d) (axis : Fin d) (lo hi depth grow wall : ℤ)
    (hD : 0 ≤ depth) (hG : 0 ≤ grow) (hW : 0 ≤ wall)
    (hNest : B.IsNestedIn A)
    (hLo : A.lower axis ≤ lo) (hHi : hi ≤ A.upper axis)
    (hSpanL : lo - A.lower axis ≤ depth) (hSpanR : A.upper axis - hi ≤ depth)
    (hWide : depth < B.upper axis - B.lower axis)
    (hLower : B.lower axis = A.lower axis ∨ depth + grow + wall ≤ B.lower axis - A.lower axis)
    (hUpper : B.upper axis = A.upper axis ∨ depth + grow + wall ≤ A.upper axis - B.upper axis) :
    B.lower axis < hi ∧ lo < B.upper axis ∧
      (B.lower axis ≤ lo ∨ grow + wall ≤ B.lower axis - lo) ∧
      (hi ≤ B.upper axis ∨ grow + wall ≤ hi - B.upper axis) := by
  obtain ⟨hBL, _, hBH⟩ := hNest axis
  refine ⟨by omega, by omega, ?_, ?_⟩
  · exact hLower.imp (fun h => h.trans_le hLo) (fun h => by omega)
  · exact hUpper.imp (fun h => hHi.trans_eq h.symm) (fun h => by omega)

theorem HalfOpenLatticeBox.fat_phaseNormalClip {d : ℕ}
    (A B : HalfOpenLatticeBox d) (axis : Fin d) (lo hi depth wide wall : ℤ)
    (hD : 0 ≤ depth) (hWidth : 0 ≤ wide)
    (hNest : B.IsNestedIn A)
    (hLo : A.lower axis ≤ lo) (hHi : hi ≤ A.upper axis)
    (hSpanL : lo - A.lower axis ≤ depth) (hSpanR : A.upper axis - hi ≤ depth)
    (hWide : wide + 2 * depth ≤ B.upper axis - B.lower axis)
    (hThin : ∀ j ≠ axis, wide ≤ B.upper j - B.lower j)
    (hLower : ∀ j ≠ axis, B.lower j = A.lower j ∨ wall ≤ B.lower j - A.lower j)
    (hUpper : ∀ j ≠ axis, B.upper j = A.upper j ∨ wall ≤ A.upper j - B.upper j)
    (hCutL : B.lower axis ≤ lo ∨ wall ≤ B.lower axis - lo)
    (hCutR : hi ≤ B.upper axis ∨ wall ≤ hi - B.upper axis) :
    let inner := phaseNormalClip B axis lo hi
    let outer := A.axisSlab axis lo hi
    inner.IsNestedIn outer ∧
    (∀ j, wide ≤ inner.upper j - inner.lower j) ∧
    (∀ j, inner.lower j = outer.lower j ∨ wall ≤ inner.lower j - outer.lower j) ∧
    ∀ j, inner.upper j = outer.upper j ∨ wall ≤ outer.upper j - inner.upper j := by
  intro inner outer
  have hRead : inner.lower axis = max lo (B.lower axis) ∧
      inner.upper axis = min hi (B.upper axis) ∧ outer.lower axis = lo ∧ outer.upper axis = hi := by
    simp [inner, outer, phaseNormalClip, HalfOpenLatticeBox.axisSlab]
  have hOther (j : Fin d) (hj : j ≠ axis) :
      inner.lower j = B.lower j ∧ inner.upper j = B.upper j ∧
      outer.lower j = A.lower j ∧ outer.upper j = A.upper j := by
    simp [inner, outer, phaseNormalClip, HalfOpenLatticeBox.axisSlab, Function.update_of_ne hj]
  have hFat : wide ≤ min hi (B.upper axis) - max lo (B.lower axis) := by
    obtain ⟨hl, _, hh⟩ := hNest axis
    omega
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro j
    by_cases hj : j = axis
    · subst j
      rw [hRead.1, hRead.2.1, hRead.2.2.1, hRead.2.2.2]
      exact ⟨le_max_left _ _, by omega, min_le_left _ _⟩
    · obtain ⟨bl, bu, al, au⟩ := hOther j hj
      simpa only [bl, bu, al, au] using hNest j
  · intro j
    by_cases hj : j = axis
    · subst j
      rwa [hRead.1, hRead.2.1]
    · obtain ⟨bl, bu, _, _⟩ := hOther j hj
      simpa only [bl, bu] using hThin j hj
  · intro j
    by_cases hj : j = axis
    · subst j
      rw [hRead.1, hRead.2.2.1]
      exact hCutL.imp (fun h => max_eq_left h) (fun h => by omega)
    · obtain ⟨bl, _, al, _⟩ := hOther j hj
      simpa only [bl, al] using hLower j hj
  · intro j
    by_cases hj : j = axis
    · subst j
      rw [hRead.2.1, hRead.2.2.2]
      exact hCutR.imp (fun h => min_eq_left h) (fun h => by omega)
    · obtain ⟨_, bu, _, au⟩ := hOther j hj
      simpa only [bu, au] using hUpper j hj

end ContinuousRectangleTilings