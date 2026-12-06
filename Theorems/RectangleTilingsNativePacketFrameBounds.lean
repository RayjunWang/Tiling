import Theorems.RectangleTilingsExteriorReceiverWindow

/-! Physical native room separation gives actual outgoing frame separation. -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section

namespace ContinuousRectangleTilings.ExteriorReceiver

theorem frame_bounds {P : Finset (Box 3)} {M a K gap : ℕ} {R : HalfOpenLatticeBox 3}
    (X : ExteriorReceiver P M a K gap R) (hR : ∀ j, R.lower j ≤ R.upper j) :
    ∀ j, R.lower j - ((a * M + gap : ℕ) : ℤ) ≤ X.frame.frame.box.lower j ∧
      X.frame.frame.box.upper j ≤ R.upper j + ((a * M + gap : ℕ) : ℤ) := by
  intro j
  have hD : (0 : ℤ) ≤ ((a * M + gap : ℕ) : ℤ) := Int.natCast_nonneg _
  by_cases hj : j = X.axis
  · subst j
    have hl := X.frame.frame.boxLower
    have hu := X.frame.frame.boxUpper
    rw [X.frame_axis] at hl hu
    have he := X.frame_level
    have hr := hR X.axis
    by_cases h : X.reflected = true
    · simp only [if_pos h] at he
      omega
    · simp only [if_neg h] at he
      omega
  · have hi := X.frame.frame.inset j (by rwa [X.frame_axis])
    have hTarget : X.receivingBox.lower j + ((a * M + gap : ℕ) : ℤ) ≤ X.frame.frame.box.lower j ∧
        X.frame.frame.box.upper j + ((a * M + gap : ℕ) : ℤ) ≤ X.receivingBox.upper j := by
      rcases (X.frame.key_pair true).mpr (Or.inr rfl) with he | he
      · rw [← he] at hi
        exact ⟨hi.1, hi.2.2.1⟩
      · rw [← he] at hi
        exact ⟨hi.2.1, hi.2.2.2⟩
    have hLo : X.receivingBox.lower j = R.lower j := by
      simp [receivingBox, HalfOpenLatticeBox.farLayerBox, HalfOpenLatticeBox.axisSlab, Function.update_of_ne hj]
    have hHi : X.receivingBox.upper j = R.upper j := by
      simp [receivingBox, HalfOpenLatticeBox.farLayerBox, HalfOpenLatticeBox.axisSlab, Function.update_of_ne hj]
    rw [hLo, hHi] at hTarget
    exact ⟨by omega, by omega⟩

/-- A physical room gap twice the packet's normal frame depth suffices
even when the two outputs enter the same coarse cell. -/
theorem frames_separated_of_native_gap {P : Finset (Box 3)} {M a K₁ K₂ gap : ℕ}
    {R S : HalfOpenLatticeBox 3} (X : ExteriorReceiver P M a K₁ gap R)
    (Y : ExteriorReceiver P M a K₂ gap S)
    (hR : ∀ j, R.lower j ≤ R.upper j) (hS : ∀ j, S.lower j ≤ S.upper j)
    (hGap : R.SeparatedBy S (2 * ((a * M + gap : ℕ) : ℤ))) :
    X.frame.frame.box.SeparatedBy Y.frame.frame.box 0 := by
  obtain ⟨j, hs | hs⟩ := hGap
  all_goals
    have hx := X.frame_bounds hR j
    have hy := Y.frame_bounds hS j
  · exact ⟨j, Or.inl (by omega)⟩
  · exact ⟨j, Or.inr (by omega)⟩

end ContinuousRectangleTilings.ExteriorReceiver
