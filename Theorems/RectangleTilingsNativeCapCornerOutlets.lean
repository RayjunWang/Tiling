import Theorems.RectangleTilingsNativeCapAnnulusCorners
import Theorems.RectangleTilingsProjectedWindowOutlet

/-! Fixed cap apertures at either lateral corner, retaining wall contacts. -/

set_option autoImplicit false
set_option maxHeartbeats 650000
noncomputable section

namespace ContinuousRectangleTilings

open TerminalEscapes SparseDetours

def nativeCapCornerAnchor (E : HalfOpenLatticeBox 2) (side : ℕ)
    (corner : Fin 2 → Bool) : Site 2 :=
  fun j => if corner j then E.lower j else E.upper j - side

def nativeCapCornerWindow (start : ℤ) (capHeight normalDepth side : ℕ)
    (reflected : Bool) (corner : Fin 2 → Bool) (E : HalfOpenLatticeBox 2) : HalfOpenLatticeBox 3 :=
  tailPrismBox (if reflected then start else start + capHeight - normalDepth) normalDepth
    (square side (nativeCapCornerAnchor E side corner))

theorem nativeCapCornerWindow_width (start : ℤ) (capHeight normalDepth side : ℕ)
    (reflected : Bool) (corner : Fin 2 → Bool) (E : HalfOpenLatticeBox 2) :
    (nativeCapCornerWindow start capHeight normalDepth side reflected corner E).upper 0 -
      (nativeCapCornerWindow start capHeight normalDepth side reflected corner E).lower 0 = normalDepth ∧
    ∀ j : Fin 2, (nativeCapCornerWindow start capHeight normalDepth side reflected corner E).lower j.succ =
        nativeCapCornerAnchor E side corner j ∧
      (nativeCapCornerWindow start capHeight normalDepth side reflected corner E).upper j.succ =
        nativeCapCornerAnchor E side corner j + side := by
  constructor
  · simp [nativeCapCornerWindow, tailPrismBox]
  · intro j
    exact ⟨rfl, rfl⟩

theorem nativeCapCornerWindow_nested (start : ℤ) (capHeight normalDepth side : ℕ)
    (reflected : Bool) (corner : Fin 2 → Bool) (E : HalfOpenLatticeBox 2) (C : HalfOpenLatticeBox 3)
    (hFace : if reflected then C.lower 0 = start else C.upper 0 = start + capHeight)
    (hNormal : (normalDepth : ℤ) ≤ C.upper 0 - C.lower 0)
    (hLateral : ∀ j : Fin 2, (if corner j then C.lower j.succ = E.lower j else C.upper j.succ = E.upper j) ∧
      (side : ℤ) ≤ C.upper j.succ - C.lower j.succ) :
    (nativeCapCornerWindow start capHeight normalDepth side reflected corner E).IsNestedIn C := by
  intro j
  refine Fin.cases ?_ (fun k => ?_) j
  · cases reflected <;>
      simp only [Bool.false_eq_true, if_false, if_true] at hFace <;>
      simp only [nativeCapCornerWindow, tailPrismBox, Bool.false_eq_true, if_false, if_true, Fin.cons_zero] <;>
      have hn : (0 : ℤ) ≤ normalDepth := Int.natCast_nonneg _ <;> omega
  · have hk := hLateral k
    change C.lower k.succ ≤ nativeCapCornerAnchor E side corner k ∧
      nativeCapCornerAnchor E side corner k ≤ nativeCapCornerAnchor E side corner k + side ∧
      nativeCapCornerAnchor E side corner k + side ≤ C.upper k.succ
    have hs : (0 : ℤ) ≤ side := Int.natCast_nonneg _
    cases hc : corner k <;> simp only [nativeCapCornerAnchor, hc, Bool.false_eq_true, if_false, if_true] at hk ⊢ <;> omega

theorem TwoAxisCondition.exists_nativeCapAnnulusCornerOutlet_three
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
        (T E B : HalfOpenLatticeBox 2) (q : Site 2) (y D R : ℤ) (reflected : Bool) (corner : Fin 2 → Bool),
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
      (∀ j, if corner j then E.lower j + (side : ℤ) ≤ (hull mesh T q y).lower j
        else (hull mesh T q y).upper j + (side : ℤ) ≤ E.upper j) →
      ∃ X : ExteriorReceiver P M a K gap (tailPrismBox start capHeight E),
        X.source = nativeCapCornerWindow start capHeight depth side reflected corner E ∧
        X.axis = 0 ∧ X.reflected = reflected ∧ X.height = outputHeight ∧
        (∀ j : Fin 2, nativeCapCornerAnchor E side corner j ≤ X.frame.frame.box.lower j.succ ∧
          X.frame.frame.box.upper j.succ ≤ nativeCapCornerAnchor E side corner j + (side : ℤ)) ∧
        FiniteRegionTiling P (nativeCapAnnulus start capHeight mesh T E q y ∪ X.output) ∧
        finiteRegionCharge P X.output = -finiteRegionCharge P (nativeCapAnnulus start capHeight mesh T E q y) := by
  classical
  obtain ⟨D₀, hD₀, fill⟩ := hP.exists_positiveProjectedWindowOutlet_three
  refine ⟨D₀, hD₀, fun M hM hD₀M => ?_⟩
  obtain ⟨minimum, hMinimum, fill⟩ := fill M hM hD₀M
  refine ⟨minimum, hMinimum, fun a hA haM => ?_⟩
  obtain ⟨K, fat, clear, hFat, hClear, fill⟩ := fill a hA haM (((2 + 2 * 7) * (2 + 2 * 7)) ^ 3)
  refine ⟨K, fat, clear, hFat, hClear, ?_⟩
  intro gap outputHeight hGap hOutput depth side start capHeight mesh T E B q y D R reflected corner
    hMesh hFM hFC hDC hT hTFat hX hQInside hyInside hD hR hQ hy hRoom
    hEGrid hTGrid hQGrid hYGrid hEWidth hCorner
  have ha : 0 < a := hMinimum.trans_le hA
  have hDepth : 0 < depth := (Nat.mul_pos ha M.pos).trans_le (Nat.le_add_right _ _)
  have hSide : 0 < side := by dsimp [side]; omega
  obtain ⟨C, hCount, _, v, hNest, hFace, hNormal, hLateral⟩ :=
    exists_nativeCapAnnulusChart_corner start capHeight mesh fat depth side T E B q y D R reflected corner
      hMesh hFat hSide hFM hFC hDC hT hTFat hX hQInside hyInside hD hR hQ hy hRoom
      hEGrid hTGrid hQGrid hYGrid hEWidth hCorner
  let S := nativeCapCornerWindow start capHeight depth side reflected corner E
  have hSource : S.IsNestedIn (C.cell v) := nativeCapCornerWindow_nested start capHeight depth side reflected corner E
    (C.cell v) hFace hNormal hLateral
  have hSourceFace : if reflected then S.lower 0 = (tailPrismBox start capHeight E).lower 0
      else S.upper 0 = (tailPrismBox start capHeight E).upper 0 := by
    cases reflected <;> simp [S, nativeCapCornerWindow, tailPrismBox]
  have hSourceDepth : ((a * M + gap : ℕ) : ℤ) ≤ S.upper 0 - S.lower 0 := by
    change (depth : ℤ) ≤ (nativeCapCornerWindow start capHeight depth side reflected corner E).upper 0 -
      (nativeCapCornerWindow start capHeight depth side reflected corner E).lower 0
    rw [(nativeCapCornerWindow_width start capHeight depth side reflected corner E).1]
  have hSourceWidth (j : Fin 3) (hj : j ≠ 0) :
      2 * ((a * M + gap : ℕ) : ℤ) + 2 * (gap : ℤ) +
        ((K * (a * M + M + gap) : ℕ) : ℤ) ≤ S.upper j - S.lower j := by
    revert hj
    refine Fin.cases ?_ (fun k => ?_) j
    · intro hj
      exact (hj rfl).elim
    · intro _
      have hw := (nativeCapCornerWindow_width start capHeight depth side reflected corner E).2 k
      change _ ≤ (nativeCapCornerWindow start capHeight depth side reflected corner E).upper k.succ -
        (nativeCapCornerWindow start capHeight depth side reflected corner E).lower k.succ
      rw [hw.1, hw.2]
      dsimp [side, depth]
      omega
  have hSub : nativeCapAnnulus start capHeight mesh T E q y ⊆ (tailPrismBox start capHeight E).finsetCells := by
    rw [← nativeCapAnnulus_exact start capHeight mesh T E q y (fun j => (hT j).2.1) hX]
    exact Finset.sdiff_subset
  obtain ⟨X, hS, hAxis, hRef, hHeight, hFrame, hPos, hCharge⟩ :=
    fill gap outputHeight hGap hOutput (tailPrismBox start capHeight E) C v S 0 reflected
      hCount hSub hNest hSource hSourceFace hSourceDepth hSourceWidth
  refine ⟨X, hS, hAxis, hRef, hHeight, ?_, hPos, hCharge⟩
  intro j
  have hf := hFrame j.succ (by simp)
  have hw := (nativeCapCornerWindow_width start capHeight depth side reflected corner E).2 j
  simpa only [S, hw.1, hw.2] using hf

end ContinuousRectangleTilings

