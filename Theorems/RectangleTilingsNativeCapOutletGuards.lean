import Theorems.RectangleTilingsNativeCapCornerSelection

/-! A late guard enlarges only the lateral cap enclosure; it does not
enlarge the early normal cap depth or the literal output aperture. -/

set_option autoImplicit false
set_option maxHeartbeats 700000
noncomputable section

namespace ContinuousRectangleTilings

open TerminalEscapes SparseDetours

theorem nativeCapCornerSquare_guard (E H : HalfOpenLatticeBox 2) (side guard : ℕ)
    (corner : Fin 2 → Bool)
    (hCorner : ∀ j, if corner j then E.lower j + ((side + guard : ℕ) : ℤ) ≤ H.lower j
      else H.upper j + ((side + guard : ℕ) : ℤ) ≤ E.upper j) :
    (square side (nativeCapCornerAnchor E side corner)).SeparatedBy H (guard : ℤ) := by
  refine ⟨0, ?_⟩
  have hC := hCorner 0
  cases hc : corner 0
  · simp only [hc, Bool.false_eq_true, if_false] at hC
    right
    change H.upper 0 + (guard : ℤ) ≤ nativeCapCornerAnchor E side corner 0
    simp only [nativeCapCornerAnchor, hc, Bool.false_eq_true, if_false]
    push_cast at hC
    omega
  · simp only [hc, if_true] at hC
    left
    change nativeCapCornerAnchor E side corner 0 + side + (guard : ℤ) ≤ H.lower 0
    simp only [nativeCapCornerAnchor, hc, if_true]
    simpa only [Nat.cast_add, add_assoc] using hC

theorem TwoAxisCondition.exists_guardedNativeCapAnnulusOutlet_three
    {P : Finset (Box 3)} (hP : TwoAxisCondition P) :
    ∃ D₀ : ℕ, 0 < D₀ ∧
      ∀ (M : ℕ+) (_hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)), D₀ ≤ (M : ℕ) →
      ∃ minimum : ℕ, 0 < minimum ∧
      ∀ a : ℕ, minimum ≤ a → Nat.ModEq (M : ℕ) a 1 →
      ∃ K fat clear : ℕ, 0 < fat ∧ 0 < clear ∧
      ∀ gap outputHeight : ℕ, clear ≤ gap → a * M + gap ≤ outputHeight →
      let depth := a * M + gap
      let side := 2 * depth + 2 * gap + K * (a * M + M + gap)
      ∀ (guard : ℕ) (start : ℤ) (capHeight mesh : ℕ)
        (T E B : HalfOpenLatticeBox 2) (q : Site 2) (y D R : ℤ) (reflected : Bool),
      0 < mesh → fat ≤ mesh → fat ≤ capHeight → depth ≤ capHeight →
      T.IsNestedIn E → (∀ j, (mesh : ℤ) ≤ T.upper j - T.lower j) →
      (T.upper 0 ≤ q 0 ∨ q 0 + (mesh : ℤ) ≤ T.lower 0) →
      (∀ j, E.lower j < q j ∧ q j + (mesh : ℤ) < E.upper j) →
      (E.lower 1 ≤ y ∧ y + (mesh : ℤ) ≤ E.upper 1) →
      0 ≤ D → 0 ≤ R → (∀ j, |q j - T.lower j| ≤ D) → |y - T.lower 1| ≤ R →
      (∀ j, T.upper j - T.lower j + 2 * (D + R) < E.upper j - E.lower j) →
      HasRegularEndpoints B mesh E → HasRegularEndpoints B mesh T →
      (∀ j, RegularCutAt B mesh j (q j) ∧ RegularCutAt B mesh j (q j + (mesh : ℤ))) →
      (RegularCutAt B mesh 1 y ∧ RegularCutAt B mesh 1 (y + (mesh : ℤ))) →
      (∀ j, (side : ℤ) ≤ E.upper j - E.lower j) →
      (∀ j, (hull mesh T q y).upper j - (hull mesh T q y).lower j + 2 * ((side + guard : ℕ) : ℤ) ≤ E.upper j - E.lower j) →
      ∃ corner : Fin 2 → Bool, ∃ X : ExteriorReceiver P M a K gap (tailPrismBox start capHeight E),
        X.source = nativeCapCornerWindow start capHeight depth side reflected corner E ∧
        X.axis = 0 ∧ X.reflected = reflected ∧ X.height = outputHeight ∧
        (∀ j : Fin 2, nativeCapCornerAnchor E side corner j ≤ X.frame.frame.box.lower j.succ ∧
          X.frame.frame.box.upper j.succ ≤ nativeCapCornerAnchor E side corner j + (side : ℤ)) ∧
        (square side (nativeCapCornerAnchor E side corner)).SeparatedBy (hull mesh T q y) (guard : ℤ) ∧
        FiniteRegionTiling P (nativeCapAnnulus start capHeight mesh T E q y ∪ X.output) ∧
        finiteRegionCharge P X.output = -finiteRegionCharge P (nativeCapAnnulus start capHeight mesh T E q y) := by
  classical
  obtain ⟨D₀, hD₀, fill⟩ := hP.exists_nativeCapAnnulusCornerOutlet_three
  refine ⟨D₀, hD₀, fun M hM hD₀M => ?_⟩
  obtain ⟨minimum, hMinimum, fill⟩ := fill M hM hD₀M
  refine ⟨minimum, hMinimum, fun a hA haM => ?_⟩
  obtain ⟨K, fat, clear, hFat, hClear, fill⟩ := fill a hA haM
  refine ⟨K, fat, clear, hFat, hClear, ?_⟩
  intro gap outputHeight hGap hOutput depth side guard start capHeight mesh T E B q y D R reflected
    hMesh hFM hFC hDC hT hTFat hX hQInside hyInside hD hR hQ hy hRoom
    hEGrid hTGrid hQGrid hYGrid hEWidth hWide
  obtain ⟨corner, hCorner⟩ := exists_boxCorner_clearance E (hull mesh T q y) (side + guard) hWide
  have hBasic (j : Fin 2) :
      if corner j then E.lower j + (side : ℤ) ≤ (hull mesh T q y).lower j
      else (hull mesh T q y).upper j + (side : ℤ) ≤ E.upper j := by
    have hC := hCorner j
    have hg : (0 : ℤ) ≤ guard := Int.natCast_nonneg _
    cases hc : corner j <;> simp only [hc, Bool.false_eq_true, if_false, if_true] at hC ⊢ <;>
      push_cast at hC <;> omega
  obtain ⟨X, hSource, hAxis, hRef, hHeight, hFrame, hPositive, hCharge⟩ :=
    fill gap outputHeight hGap hOutput start capHeight mesh T E B q y D R reflected corner
      hMesh hFM hFC hDC hT hTFat hX hQInside hyInside hD hR hQ hy hRoom
      hEGrid hTGrid hQGrid hYGrid hEWidth hBasic
  exact ⟨corner, X, hSource, hAxis, hRef, hHeight, hFrame,
    nativeCapCornerSquare_guard E (hull mesh T q y) side guard corner hCorner, hPositive, hCharge⟩

end ContinuousRectangleTilings

