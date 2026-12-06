import Theorems.RectangleTilingsUniformFourPhaseSpine
import Theorems.RectangleTilingsTwoWindowGridPhase
import Theorems.RectangleTilingsSelectedLiteralPhaseWindow
import Theorems.RectangleTilingsUniformPeriods

/-! Coordinate the common period, residue-one baseline, phase pad and
fixed source grid floors before count-dependent phase geometry. -/

set_option autoImplicit false
set_option maxHeartbeats 750000
noncomputable section

namespace ContinuousRectangleTilings

theorem bound_le_twoWindowGridPhaseWidth (period bound depth : ℕ) :
    bound ≤ twoWindowGridPhaseWidth period bound depth := by
  dsimp only [twoWindowGridPhaseWidth, endpointAvoidanceWidth]
  omega

theorem fineMinimum_le_sharedGrid (fineMinimum bound period gridMesh : ℕ) (depth : Fin 3 → ℕ)
    (hFine : fineMinimum ≤ bound)
    (hGrid : ∀ axis, twoWindowGridPhaseWidth period bound (depth axis) ≤ gridMesh) :
    fineMinimum ≤ gridMesh :=
  hFine.trans ((bound_le_twoWindowGridPhaseWidth period bound (depth 0)).trans (hGrid 0))

theorem exists_baseline_modEq_one_ge (M : ℕ+) (minimum : ℕ) :
    ∃ a : ℕ, minimum ≤ a ∧ 0 < a ∧ Nat.ModEq (M : ℕ) a 1 := by
  refine ⟨(M : ℕ) * (minimum + 1) + 1, ?_, by omega, ?_⟩
  · have h := Nat.le_mul_of_pos_left (minimum + 1) M.pos
    omega
  · change ((M : ℕ) * (minimum + 1) + 1) % (M : ℕ) = 1 % (M : ℕ)
    simp [Nat.add_mod]

theorem exists_phasePeriod_and_baseline {d : ℕ} (P : Finset (Box d)) (periodFloor : ℕ)
    (baselineFloor : ℕ+ → ℕ) :
    ∃ M : ℕ+, periodFloor ≤ (M : ℕ) ∧ (∀ T ∈ P, ∀ j, (T j : ℕ) ∣ (M : ℕ)) ∧
      ∃ a : ℕ, baselineFloor M ≤ a ∧ 0 < a ∧ Nat.ModEq (M : ℕ) a 1 := by
  obtain ⟨m, hm, hFloor, hPeriod⟩ := exists_admissible_period_ge P periodFloor
  let M : ℕ+ := ⟨m, hm⟩
  obtain ⟨a, ha, hPositive, hMod⟩ := exists_baseline_modEq_one_ge M (baselineFloor M)
  exact ⟨M, hFloor, hPeriod, a, ha, hPositive, hMod⟩

theorem exists_commonPhasePad_and_sourceBound (M capMinimum fineMinimum oldPad rawBound minWidth : ℕ) :
    ∃ pad bound : ℕ, capMinimum ≤ pad ∧ oldPad ≤ pad ∧ rawBound ≤ bound ∧
      minWidth + M ≤ bound ∧ fineMinimum ≤ bound := by
  exact ⟨max capMinimum oldPad, max rawBound (max (minWidth + M) fineMinimum),
    le_max_left _ _, le_max_right _ _, le_max_left _ _,
    (le_max_left _ _).trans (le_max_right _ _), (le_max_right _ _).trans (le_max_right _ _)⟩

theorem SelectedLiteralPhaseWindow.projected_cap_bounds
    {M : ℕ+} {A : HalfOpenLatticeBox 3} {r : CollectorPhaseGroup M} {pad : ℕ}
    (W : SelectedLiteralPhaseWindow A r pad) (e : Fin 3 ≃ Fin 3) (he : e 0 = r.1)
    (capMinimum : ℕ) (hMinimum : capMinimum ≤ pad) :
    (∀ b : Bool, phaseCapSideDepth (A.reindex e) W.start W.finish b = 0 ∨
      capMinimum ≤ phaseCapSideDepth (A.reindex e) W.start W.finish b) ∧
    W.start - (A.reindex e).lower 0 ≤ ((pad + (M : ℕ) : ℕ) : ℤ) ∧
      (A.reindex e).upper 0 - W.finish ≤ ((pad + (M : ℕ) : ℕ) : ℤ) := by
  have hLower : (A.reindex e).lower 0 = A.lower r.1 := by
    change A.lower (e 0) = _
    rw [he]
  have hUpper : (A.reindex e).upper 0 = A.upper r.1 := by
    change A.upper (e 0) = _
    rw [he]
  have hLow : W.start = A.lower r.1 ∨ (pad : ℤ) ≤ W.start - A.lower r.1 := by
    have hw := W.lowerAtWall
    by_cases h : A.lower r.1 ≡ (r.2.val : ℤ) [ZMOD (M : ℤ)]
    · exact Or.inl (by simpa only [h, if_true] using hw)
    · exact Or.inr (by simpa only [h, if_false] using hw)
  have hUp : W.finish = A.upper r.1 ∨ (pad : ℤ) ≤ A.upper r.1 - W.finish := by
    have hw := W.upperAtWall
    change (if A.upper r.1 ≡ (r.2.val : ℤ) [ZMOD (M : ℤ)] then W.finish = A.upper r.1
      else (pad : ℤ) ≤ A.upper r.1 - W.finish) at hw
    by_cases h : A.upper r.1 ≡ (r.2.val : ℤ) [ZMOD (M : ℤ)]
    · exact Or.inl (by simpa only [h, if_true] using hw)
    · exact Or.inr (by simpa only [h, if_false] using hw)
  have hMin : (capMinimum : ℤ) ≤ pad := Int.ofNat_le.mpr hMinimum
  refine ⟨?_, ?_, ?_⟩
  · intro b
    cases b
    · simp only [phaseCapSideDepth, Bool.false_eq_true, if_false, hLower]
      rcases hLow with hLow | hLow
      · exact Or.inl (by simp [hLow])
      · exact Or.inr (by omega)
    · simp only [phaseCapSideDepth, if_true, hUpper]
      rcases hUp with hUp | hUp
      · exact Or.inl (by simp [hUp])
      · exact Or.inr (by omega)
  · rw [hLower]
    exact W.lowerDepth.le
  · rw [hUpper]
    exact W.upperDepth.le

end ContinuousRectangleTilings
