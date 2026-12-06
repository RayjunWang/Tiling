import Theorems.RectangleTilingsNativeCapCornerOutlets

/-! Actual cap-corner selection and the exact unchanged-native partition. -/

set_option autoImplicit false
set_option maxHeartbeats 650000
noncomputable section

namespace ContinuousRectangleTilings

open TerminalEscapes

theorem exists_boxCorner_clearance {d : ℕ} (E H : HalfOpenLatticeBox d) (side : ℕ)
    (hWidth : ∀ j, H.upper j - H.lower j + 2 * (side : ℤ) ≤ E.upper j - E.lower j) :
    ∃ corner : Fin d → Bool, ∀ j,
      if corner j then E.lower j + (side : ℤ) ≤ H.lower j
      else H.upper j + (side : ℤ) ≤ E.upper j := by
  classical
  let corner : Fin d → Bool := fun j => decide (E.lower j + (side : ℤ) ≤ H.lower j)
  refine ⟨corner, ?_⟩
  intro j
  by_cases hj : E.lower j + (side : ℤ) ≤ H.lower j
  · simpa [corner, hj] using hj
  · have hw := hWidth j
    have hu : H.upper j + (side : ℤ) ≤ E.upper j := by omega
    simpa [corner, hj] using hu

theorem nativeCapAnnulus_union_escape (start : ℤ) (height mesh : ℕ)
    (T E : HalfOpenLatticeBox 2) (q : Site 2) (y : ℤ)
    (hSub : cells mesh T q y ⊆ E.finsetCells) :
    nativeCapAnnulus start height mesh T E q y ∪
      tailPrismCells start height (cells mesh T q y) = (tailPrismBox start height E).finsetCells := by
  classical
  ext u
  simp only [nativeCapAnnulus, exterior, Finset.mem_union, mem_tailPrismCells,
    Finset.mem_sdiff, ← tailPrismCells_box]
  have hs := hSub (a := fun j => u j.succ)
  tauto

theorem nativeCapAnnulus_disjoint_escape (start : ℤ) (height mesh : ℕ)
    (T E : HalfOpenLatticeBox 2) (q : Site 2) (y : ℤ) :
    Disjoint (nativeCapAnnulus start height mesh T E q y)
      (tailPrismCells start height (cells mesh T q y)) := by
  classical
  apply Finset.disjoint_left.mpr
  intro u hu hv
  have hu' := (mem_tailPrismCells _ _ _ u).mp hu
  have hv' := (mem_tailPrismCells _ _ _ u).mp hv
  exact (Finset.mem_sdiff.mp hu'.2.2).2 hv'.2.2

theorem TwoAxisCondition.exists_nativeCapAnnulusOutlet_chooseCorner_three
    {P : Finset (Box 3)} (hP : TwoAxisCondition P) :
    ∃ D₀ : ℕ, 0 < D₀ ∧
      ∀ (M : ℕ+) (_hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)), D₀ ≤ (M : ℕ) →
      ∃ minimum : ℕ, 0 < minimum ∧
      ∀ a : ℕ, minimum ≤ a → Nat.ModEq (M : ℕ) a 1 →
      ∃ K fat clear : ℕ, 0 < fat ∧ 0 < clear ∧
      ∀ gap outputHeight : ℕ, clear ≤ gap → a * M + gap ≤ outputHeight →
      let depth := a * M + gap
      let side := 2 * depth + 2 * gap + K * (a * M + M + gap)
      ∀ (start : ℤ) (capHeight mesh : ℕ)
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
      (∀ j, (hull mesh T q y).upper j - (hull mesh T q y).lower j + 2 * (side : ℤ) ≤ E.upper j - E.lower j) →
      ∃ corner : Fin 2 → Bool, ∃ X : ExteriorReceiver P M a K gap (tailPrismBox start capHeight E),
        X.source = nativeCapCornerWindow start capHeight depth side reflected corner E ∧
        X.axis = 0 ∧ X.reflected = reflected ∧ X.height = outputHeight ∧
        (∀ j : Fin 2, nativeCapCornerAnchor E side corner j ≤ X.frame.frame.box.lower j.succ ∧
          X.frame.frame.box.upper j.succ ≤ nativeCapCornerAnchor E side corner j + (side : ℤ)) ∧
        FiniteRegionTiling P (nativeCapAnnulus start capHeight mesh T E q y ∪ X.output) ∧
        finiteRegionCharge P X.output = -finiteRegionCharge P (nativeCapAnnulus start capHeight mesh T E q y) := by
  classical
  obtain ⟨D₀, hD₀, fill⟩ := hP.exists_nativeCapAnnulusCornerOutlet_three
  refine ⟨D₀, hD₀, fun M hM hD₀M => ?_⟩
  obtain ⟨minimum, hMinimum, fill⟩ := fill M hM hD₀M
  refine ⟨minimum, hMinimum, fun a hA haM => ?_⟩
  obtain ⟨K, fat, clear, hFat, hClear, fill⟩ := fill a hA haM
  refine ⟨K, fat, clear, hFat, hClear, ?_⟩
  intro gap outputHeight hGap hOutput depth side start capHeight mesh T E B q y D R reflected
    hMesh hFM hFC hDC hT hTFat hX hQInside hyInside hD hR hQ hy hRoom
    hEGrid hTGrid hQGrid hYGrid hEWidth hWide
  obtain ⟨corner, hCorner⟩ := exists_boxCorner_clearance E (hull mesh T q y) side hWide
  obtain ⟨X, h⟩ := fill gap outputHeight hGap hOutput start capHeight mesh T E B q y D R reflected corner
    hMesh hFM hFC hDC hT hTFat hX hQInside hyInside hD hR hQ hy hRoom
    hEGrid hTGrid hQGrid hYGrid hEWidth hCorner
  exact ⟨corner, X, h⟩

end ContinuousRectangleTilings

