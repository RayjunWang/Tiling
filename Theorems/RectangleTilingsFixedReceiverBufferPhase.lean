import Theorems.RectangleTilingsFixedReceiverBuffer

/-! Fixed receiver buffers can preserve every original period phase. -/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

theorem exists_periodicReceiverBuffer (M : ℕ+) (fat clear : ℕ) :
    ∃ buffer : ℕ, fat ≤ buffer ∧ clear ≤ buffer ∧ (M : ℕ) ∣ buffer := by
  let buffer := (M : ℕ) * (fat + clear + 1)
  have hM : 1 ≤ (M : ℕ) := M.pos
  have hSize : fat + clear + 1 ≤ buffer := by
    simpa only [one_mul] using Nat.mul_le_mul_right (fat + clear + 1) hM
  exact ⟨buffer, by omega, by omega, dvd_mul_right _ _⟩

theorem fixedReceiverBuffer_endpoint_phases (R : HalfOpenLatticeBox 3) (axis : Fin 3)
    (reflected : Bool) (buffer M : ℕ) (hBuffer : M ∣ buffer) :
    ∀ j, (fixedReceiverBuffer R axis reflected buffer).lower j ≡ R.lower j [ZMOD (M : ℤ)] ∧
      (fixedReceiverBuffer R axis reflected buffer).upper j ≡ R.upper j [ZMOD (M : ℤ)] := by
  have hDiv : (M : ℤ) ∣ (buffer : ℤ) := Int.natCast_dvd_natCast.mpr hBuffer
  have hPhase : (buffer : ℤ) ≡ 0 [ZMOD (M : ℤ)] := Int.modEq_zero_iff_dvd.mpr hDiv
  intro j
  by_cases hj : j = axis
  · subst j
    cases reflected
    · simp only [fixedReceiverBuffer, Bool.false_eq_true, if_false, HalfOpenLatticeBox.axisSlab,
        Function.update_self]
      exact ⟨Int.ModEq.refl _, by simpa only [add_zero] using (Int.ModEq.refl (R.upper axis)).add hPhase⟩
    · simp only [fixedReceiverBuffer, if_true, HalfOpenLatticeBox.axisSlab, Function.update_self]
      exact ⟨by simpa only [sub_zero] using (Int.ModEq.refl (R.lower axis)).sub hPhase, Int.ModEq.refl _⟩
  · obtain ⟨hl, hu⟩ := (fixedReceiverBuffer_keeps_cap_face R axis reflected buffer).2 j hj
    rw [hl, hu]
    exact ⟨Int.ModEq.refl _, Int.ModEq.refl _⟩

end ContinuousRectangleTilings
