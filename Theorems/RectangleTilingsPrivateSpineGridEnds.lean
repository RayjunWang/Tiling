import Theorems.RectangleTilingsRegularGrid

/-! Independently selected left and right regular-grid spine endpoints.
The actual final residue cell is retained in the grid definition, while
both chosen endpoints have the requested positive outer margin. -/

set_option autoImplicit false
set_option maxHeartbeats 4400000
noncomputable section

namespace ContinuousRectangleTilings

theorem exists_regularSpineEnds (start : ℤ) (N C margin a : ℕ)
    (hC : 0 < C) (hMargin : 0 < margin) (hRoom : 2 * margin + 4 * C + a ≤ N) :
    ∃ left right : ℕ, left ≤ N / C ∧ right ≤ N / C ∧
      start + (margin : ℤ) ≤ regularIntervalCut start N C left ∧
      regularIntervalCut start N C left ≤ start + (margin : ℤ) + 2 * (C : ℤ) ∧
      start + (N : ℤ) - margin - 2 * (C : ℤ) ≤ regularIntervalCut start N C right ∧
      regularIntervalCut start N C right ≤ start + (N : ℤ) - margin ∧
      (a : ℤ) ≤ regularIntervalCut start N C right - regularIntervalCut start N C left ∧
      (∀ k ≤ N / C, start + (margin : ℤ) ≤ regularIntervalCut start N C k →
        regularIntervalCut start N C left ≤ regularIntervalCut start N C k) ∧
      (∀ k ≤ N / C, regularIntervalCut start N C k ≤ start + (N : ℤ) - margin →
        regularIntervalCut start N C k ≤ regularIntervalCut start N C right) := by
  have hN : C ≤ N := by omega
  have hRoomInt : 2 * (margin : ℤ) + 4 * (C : ℤ) + a ≤ N := by exact_mod_cast hRoom
  have hCInt : (0 : ℤ) < C := Int.natCast_pos.mpr hC
  have hMarginInt : (0 : ℤ) < margin := Int.natCast_pos.mpr hMargin
  let cut := regularIntervalCut start N C
  have hs := regularIntervalCut_strictMonoOn start N C hC
  obtain ⟨l, hl, _⟩ := existsUnique_regularIntervalCell start N C hC hN (start + (margin : ℤ))
    ⟨by omega, by omega⟩
  obtain ⟨r, hr, _⟩ := existsUnique_regularIntervalCell start N C hC hN (start + (N : ℤ) - margin)
    ⟨by omega, by omega⟩
  have hwL := (regularIntervalCut_width start N C l.val hC l.isLt).2
  have hwR := (regularIntervalCut_width start N C r.val hC r.isLt).2
  have hRight : ∀ k ≤ N / C, cut k ≤ start + (N : ℤ) - margin → cut k ≤ cut r.val := by
    intro k hk hku
    by_cases hkr : k ≤ r.val
    · exact hs.monotoneOn hk r.isLt.le hkr
    · have hh : cut (r.val + 1) ≤ cut k :=
        hs.monotoneOn (show r.val + 1 ≤ N / C by omega) hk (by omega)
      have hu := hr.2
      exact (not_lt_of_ge (hh.trans hku) hu).elim
  have hRightLow : start + (N : ℤ) - margin - 2 * (C : ℤ) ≤ cut r.val := by
    change regularIntervalCut start N C r.val ≤ start + (N : ℤ) - margin ∧
      start + (N : ℤ) - margin < regularIntervalCut start N C (r.val + 1) at hr
    dsimp only [cut]
    omega
  by_cases he : start + (margin : ℤ) = cut l.val
  · refine ⟨l.val, r.val, l.isLt.le, r.isLt.le, he.le, ?_, hRightLow, hr.1, ?_, ?_, hRight⟩
    · dsimp only [cut] at he
      omega
    · change (a : ℤ) ≤ cut r.val - cut l.val
      omega
    · intro k hk hku
      exact he.ge.trans hku
  · have hLeft : ∀ k ≤ N / C, start + (margin : ℤ) ≤ cut k → cut (l.val + 1) ≤ cut k := by
      intro k hk hku
      by_cases hlk : l.val + 1 ≤ k
      · exact hs.monotoneOn (show l.val + 1 ≤ N / C by omega) hk hlk
      · have hh : cut k ≤ cut l.val := hs.monotoneOn hk l.isLt.le (by omega)
        have hlo := hl.1
        change cut l.val ≤ start + (margin : ℤ) at hlo
        exact (he (le_antisymm (hku.trans hh) hlo)).elim
    have hLeftHigh : cut (l.val + 1) ≤ start + (margin : ℤ) + 2 * (C : ℤ) := by
      have hlo := hl.1
      dsimp only [cut]
      omega
    refine ⟨l.val + 1, r.val, l.isLt, r.isLt.le, hl.2.le, hLeftHigh, hRightLow, hr.1, ?_, hLeft, hRight⟩
    change (a : ℤ) ≤ cut r.val - cut (l.val + 1)
    omega

end ContinuousRectangleTilings
