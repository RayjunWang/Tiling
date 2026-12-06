import Theorems.RectangleTilingsCoarseWholeFingerRooms

/-! Construct actual whole native rooms with late coarse normal cuts and an independent original period. -/

set_option autoImplicit false
set_option maxHeartbeats 3000000
noncomputable section

namespace ContinuousRectangleTilings

theorem exists_coarseRawWholeFingerRooms_period {κ : Type} [Fintype κ]
    (ambient : HalfOpenLatticeBox 3) (physical : κ → HalfOpenLatticeBox 3)
    (mesh normalPeriod : ℕ+) (hPeriod : (normalPeriod : ℕ) ∣ (mesh : ℕ))
    (bound capDepth : ℕ) (lo hi phase : ℤ)
    (hAmbient : ∀ j, ((bound + mesh : ℕ) : ℤ) ≤ ambient.upper j - ambient.lower j)
    (hInside : ∀ i, (physical i).IsNestedIn ambient)
    (hPositive : ∀ i j, (physical i).lower j < (physical i).upper j)
    (hBound : ∀ i j, (physical i).upper j - (physical i).lower j ≤ (bound : ℤ))
    (hLower : ∀ i j, (physical i).lower j = ambient.lower j ∨
      ((2 * capDepth + 10 * (mesh : ℕ) : ℕ) : ℤ) ≤ (physical i).lower j - ambient.lower j)
    (hUpper : ∀ i j, (physical i).upper j = ambient.upper j ∨
      ((2 * capDepth + 10 * (mesh : ℕ) : ℕ) : ℤ) ≤ ambient.upper j - (physical i).upper j)
    (hLo : ambient.lower 0 ≤ lo) (hHi : hi ≤ ambient.upper 0)
    (hLoPhase : lo ≡ phase [ZMOD (normalPeriod : ℤ)]) (hHiPhase : hi ≡ phase [ZMOD (normalPeriod : ℤ)])
    (hCapLo : lo - ambient.lower 0 ≤ (capDepth : ℤ))
    (hCapHi : ambient.upper 0 - hi ≤ (capDepth : ℤ))
    (hSpan : 6 * (mesh : ℤ) ≤ hi - lo) :
    ∃ (room : κ → HalfOpenLatticeBox 3) (lower upper : κ → ℕ),
      RawWholeFingerGeometry mesh bound capDepth ambient physical room lo hi phase normalPeriod ∧
      (∀ i, (physical i).lower 0 ≠ ambient.lower 0 → lo < (room i).lower 0) ∧
      (∀ i, (physical i).upper 0 ≠ ambient.upper 0 → (room i).upper 0 < hi) ∧
      ∀ i, lower i ≤ (hi - lo).toNat / (mesh : ℕ) ∧ upper i ≤ (hi - lo).toNat / (mesh : ℕ) ∧
        max lo ((room i).lower 0) = regularIntervalCut lo (hi - lo).toNat mesh (lower i) ∧
        min hi ((room i).upper 0) = regularIntervalCut lo (hi - lo).toNat mesh (upper i) := by
  have hPeriodLe : (normalPeriod : ℕ) ≤ (mesh : ℕ) := Nat.le_of_dvd mesh.pos hPeriod
  have hLowerWeak (i j) : (physical i).lower j = ambient.lower j ∨
      (wholeFingerExpansion mesh capDepth : ℤ) ≤ (physical i).lower j - ambient.lower j := by
    rcases hLower i j with hc | hh
    · exact Or.inl hc
    · right
      dsimp only [wholeFingerExpansion]
      push_cast at hh ⊢
      omega
  have hUpperWeak (i j) : (physical i).upper j = ambient.upper j ∨
      (wholeFingerExpansion mesh capDepth : ℤ) ≤ ambient.upper j - (physical i).upper j := by
    rcases hUpper i j with hc | hh
    · exact Or.inl hc
    · right
      dsimp only [wholeFingerExpansion]
      push_cast at hh ⊢
      omega
  obtain ⟨oldRoom, _, _, hLoss, hGeometry⟩ := exists_rawWholeFingerRooms_period_strict_with_normal_bounds
    ambient physical mesh normalPeriod hPeriodLe bound capDepth lo hi phase hAmbient hInside hPositive hBound
    hLowerWeak hUpperWeak hLo hHi hLoPhase hHiPhase hCapLo hCapHi hSpan
  exact hGeometry.exists_coarsened_normal_rooms hLoss (fun i => hBound i 0) hLo hHi hCapLo hCapHi
    (fun i => hLower i 0) (fun i => hUpper i 0) hPeriod hLoPhase hHiPhase

end ContinuousRectangleTilings
