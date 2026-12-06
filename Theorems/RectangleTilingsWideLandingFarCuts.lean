import Theorems.RectangleTilingsWideLandingMargins

/-! The last native cut interval retains the full requested depth. -/
set_option autoImplicit false
set_option maxHeartbeats 3000000
noncomputable section

namespace ContinuousRectangleTilings

open RectilinearNetworkSkeleton

/-- Every non-boundary height lies behind the wide landing plane.
This is the literal `room` condition used by the positive receiver
construction. No upper auxiliary or global count is used here. -/
theorem nativeLandingLevels_farDepth {I : Type} [Fintype I] {T minSpan extra : ℕ}
    (mode : OpenCornerExteriorMode) (F R : HalfOpenLatticeBox 3) (f L : Fin 3 → ℕ) (s : Fin 3 → Bool)
    (axis : I → Fin 3) (E : ∀ t, StackedPhysicalExit T minSpan extra F f L s (axis t))
    (far : I → Site 3) (wing : ℕ) (p : ℤ) (depth : ℕ)
    (hCutL : R.lower 2 ≤ p) (hCutU : p ≤ R.upper 2)
    (hDepth : (depth : ℤ) ≤ if s 2 then p - R.lower 2 else R.upper 2 - p) :
    let before := nativeBeforeLanding R (s 2) p
    let old := nativeBentChartBoxes mode F f L s axis E far
    let all := nativeLandingChartBoxes mode F R f L s axis E far wing p
    (∀ t, (old t).IsNestedIn before) →
    (∀ t, (placedGridRoom T (far t)).IsNestedIn before) →
    ∀ x ∈ bentTrackChartLevels R all 2,
      if s 2 then R.lower 2 < x → (depth : ℤ) ≤ x - R.lower 2
      else x < R.upper 2 → (depth : ℤ) ≤ R.upper 2 - x := by
  intro before old all hOld hRoom x hx
  have hLocal : (if s 2 then p ≤ x else x ≤ p) ∨ x = (if s 2 then R.lower 2 else R.upper 2) := by
    simp only [bentTrackChartLevels, Finset.mem_insert, Finset.mem_biUnion, Finset.mem_univ,
      true_and, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | ⟨t, ht⟩
    · cases s 2 <;> simp [hCutL]
    · cases s 2 <;> simp [hCutU]
    · rcases t with t | ⟨t, b⟩
      · left
        change x = (old t).lower 2 ∨ x = (old t).upper 2 at ht
        have hb := hOld t 2
        cases hs : s 2 <;> simp [before, nativeBeforeLanding, HalfOpenLatticeBox.axisSlab, hs] at hb ⊢ <;>
          (rcases ht with h | h) <;> omega
      · cases b
        · left
          have hb := hRoom t 2
          cases hs : s 2 <;> simp [all, before, nativeLandingChartBoxes, nativeDeliveryColumn, nativeDeliveryEnd,
            nativeBeforeLanding, HalfOpenLatticeBox.axisSlab, hs] at hb ht ⊢ <;> (rcases ht with h | h) <;> omega
        · cases hs : s 2 <;>
            simp [all, nativeLandingChartBoxes, nativeLandingRoom, HalfOpenLatticeBox.axisSlab, hs] at ht ⊢ <;>
            (rcases ht with h | h) <;> omega
  cases hs : s 2 <;> simp [hs] at hLocal hDepth ⊢ <;> omega

end ContinuousRectangleTilings
