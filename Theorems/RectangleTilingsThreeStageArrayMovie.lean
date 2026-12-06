import Theorems.RectangleTilingsPeriodicRoomArrayUpdates
import Theorems.RectangleTilingsArrayPhasePruning
import Theorems.RectangleTilingsChronologicalArrayMovie

/-! Exact zero-phase interfaces and the three-stage array movie. -/

set_option autoImplicit false
set_option maxHeartbeats 2100000
noncomputable section

namespace ContinuousRectangleTilings.ProjectedArray

variable {P : Finset (Box 4)} {movie : Fin 4} {scale : ℕ} {base : Finset (Site 3)}

namespace ArrayBoundary

theorem below_eq_empty_of_height_zero (A : ArrayBoundary P movie scale) (start : ℤ)
    (hZero : ∀ p ∈ A.carriers, A.height p = 0) : A.below start = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro u hu
  obtain ⟨p, hp, hu⟩ := Finset.mem_biUnion.mp hu
  have h := (mem_extrudedRegion _ _ _ _ _).mp hu
  have hl := h.1
  have hh : u movie < start + (A.height p : ℤ) := h.2.1
  rw [hZero p hp] at hh
  omega

theorem above_eq_empty_of_height_top (A : ArrayBoundary P movie scale) (start : ℤ) (H : ℕ)
    (hTop : ∀ p ∈ A.carriers, A.height p = H) : A.above start H = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro u hu
  obtain ⟨p, hp, hu⟩ := Finset.mem_biUnion.mp hu
  have h := (mem_extrudedRegion _ _ _ _ _).mp hu
  have hh : u movie < start + (A.height p : ℤ) + ((H - A.height p : ℕ) : ℤ) := h.2.1
  have hl := h.1
  change start + (A.height p : ℤ) ≤ u movie at hl
  rw [hTop p hp] at hl
  rw [hTop p hp, Nat.sub_self] at hh
  omega

end ArrayBoundary

namespace PositiveArrayStage

/-- Exchange boundary metadata when the literal removed regions agree. -/
theorem changeBoundaries {A B C D : ArrayBoundary P movie scale} {R : Finset (Site 4)}
    {start : ℤ} {H : ℕ} (h : PositiveArrayStage base A B R start H)
    (hC : C.Fits base H) (hD : D.Fits base H)
    (hIn : C.below start = A.below start) (hOut : D.above start H = B.above start H) :
    PositiveArrayStage base C D R start H := by
  refine ⟨hC, hD, h.reserveSubset, ?_, ?_, ?_⟩
  · rw [hIn, hOut]
    exact h.boundaryDisjoint
  · rw [hIn, hOut]
    exact h.reserveDisjoint
  · rw [hIn, hOut]
    exact h.positive

theorem emptyInput_of_zeroHeight {A B : ArrayBoundary P movie scale} {R : Finset (Site 4)}
    {start : ℤ} {H : ℕ} (h : PositiveArrayStage base A B R start H)
    (hZero : ∀ p ∈ A.carriers, A.height p = 0) :
    PositiveArrayStage base (ArrayBoundary.empty P movie scale) B R start H := by
  refine h.changeBoundaries (by simp [ArrayBoundary.Fits, ArrayBoundary.empty]) h.outputFits ?_ rfl
  rw [A.below_eq_empty_of_height_zero start hZero]
  simp [ArrayBoundary.empty, ArrayBoundary.below, arrayInputPrefix]

theorem emptyOutput_of_fullHeight {A B : ArrayBoundary P movie scale} {R : Finset (Site 4)}
    {start : ℤ} {H : ℕ} (h : PositiveArrayStage base A B R start H)
    (hTop : ∀ p ∈ B.carriers, B.height p = H) :
    PositiveArrayStage base A (ArrayBoundary.empty P movie scale) R start H := by
  refine h.changeBoundaries h.inputFits (by simp [ArrayBoundary.Fits, ArrayBoundary.empty]) rfl ?_
  rw [B.above_eq_empty_of_height_top start H hTop]
  simp [ArrayBoundary.empty, ArrayBoundary.above, arrayOutputTail]

/-- The first and third stages handle the neutral rows and the middle
performs all individual updates. The output support is exactly the final
stage's literal tail after the accumulated time shift. -/
theorem append_parallelMovie {A₁ B₁ A₂ B₂ A₃ B₃ : ArrayBoundary P movie scale}
    {R₁ R₂ R₃ : Finset (Site 4)} {start : ℤ} {H K L M : ℕ}
    (first : PositiveArrayStage base A₁ B₁ R₁ start H)
    (updates : PositiveArrayStage base A₂ B₂ R₂ (start + (H : ℤ)) K)
    (last : PositiveArrayStage base A₃ B₃ R₃ (start + ((H + K : ℕ) : ℤ)) L)
    (hM : ∀ T ∈ P, (T movie : ℕ) ∣ M) (hH : M ∣ H) (hK : M ∣ K)
    (hFirst : ArrayBoundary.PhaseMatched M B₁ A₂) (hLast : ArrayBoundary.PhaseMatched M B₂ A₃) :
    PositiveArrayStage base A₁ (B₃.shiftHeight (H + K)) ((R₁ ∪ R₂) ∪ R₃) start (H + K + L) := by
  exact (first.append updates hM hH hFirst).append last hM (dvd_add hH hK) (hLast.shiftHeight_left hH)

end PositiveArrayStage
end ContinuousRectangleTilings.ProjectedArray

