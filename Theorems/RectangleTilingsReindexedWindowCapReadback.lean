import Theorems.RectangleTilingsLiteralPhaseNativeCapReadback
import Theorems.RectangleTilingsPhaseAxisRotation

/-! Keep the actual phase cuts and their two literal cap depths in
the normal-first chart. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section

namespace ContinuousRectangleTilings

theorem SelectedLiteralPhaseWindow.reindexedCapReadback {M : ℕ+} {A : HalfOpenLatticeBox 3}
    {r : CollectorPhaseGroup M} {pad : ℕ} (W : SelectedLiteralPhaseWindow A r pad)
    (e : Fin 3 ≃ Fin 3) (he : e 0 = r.1) :
    let B := A.reindex e
    B.lower 0 ≤ W.start ∧ W.finish ≤ B.upper 0 ∧ W.finish ≡ W.start [ZMOD (M : ℤ)] ∧
    W.start - B.lower 0 ≤ ((pad + (M : ℕ) : ℕ) : ℤ) ∧ B.upper 0 - W.finish ≤ ((pad + (M : ℕ) : ℕ) : ℤ) ∧
    ∀ b : Bool, phaseCapSideDepth B W.start W.finish b = 0 ∨ pad ≤ phaseCapSideDepth B W.start W.finish b := by
  intro B
  have hl : B.lower 0 = A.lower r.1 := congrArg A.lower he
  have hu : B.upper 0 = A.upper r.1 := congrArg A.upper he
  refine ⟨hl.symm ▸ W.startInside, hu.symm ▸ W.finishInside,
    W.finishPhase.trans W.startPhase.symm, ?_, ?_, ?_⟩
  · rw [hl]
    exact W.lowerDepth.le
  · rw [hu]
    exact W.upperDepth.le
  · intro b
    cases b
    · simp only [phaseCapSideDepth, Bool.false_eq_true, if_false, hl]
      have h := W.lowerAtWall
      split at h
      · exact Or.inl (by rw [h, sub_self]; rfl)
      · have hc := Int.toNat_of_nonneg (sub_nonneg.mpr W.startInside)
        exact Or.inr (Int.ofNat_le.mp (hc.symm ▸ h))
    · simp only [phaseCapSideDepth, if_true, hu]
      have h := W.upperAtWall
      change (if A.upper r.1 ≡ (r.2.val : ℤ) [ZMOD (M : ℤ)] then W.finish = A.upper r.1
        else (pad : ℤ) ≤ A.upper r.1 - W.finish) at h
      split at h
      · exact Or.inl (by rw [h, sub_self]; rfl)
      · have hc := Int.toNat_of_nonneg (sub_nonneg.mpr W.finishInside)
        exact Or.inr (Int.ofNat_le.mp (hc.symm ▸ h))

end ContinuousRectangleTilings

