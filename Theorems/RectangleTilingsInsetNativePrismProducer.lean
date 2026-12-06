import Theorems.RectangleTilingsEnlargedNativePrismChart
import Theorems.RectangleTilingsPhysicalWindowOutlet
import Theorems.RectangleTilingsInsetNativeCornerWindows
import Theorems.RectangleTilingsNativePhysicalHoleClearance

/-! A single actual positive outlet for the full enlarged native prism.
The old physical hole remains in its original, undivided source cell. -/

set_option autoImplicit false
set_option maxHeartbeats 3000000
noncomputable section

namespace ContinuousRectangleTilings

open TerminalEscapes SparseDetours

theorem TwoAxisCondition.exists_insetNativePrismOutlet_three
    {P : Finset (Box 3)} (hP : TwoAxisCondition P) :
    ∃ D₀ : ℕ, 0 < D₀ ∧
      ∀ (M : ℕ+) (_hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)), D₀ ≤ (M : ℕ) →
      ∃ minimum : ℕ, 0 < minimum ∧
      ∀ a : ℕ, minimum ≤ a → Nat.ModEq (M : ℕ) a 1 →
      ∀ oldBound : ℕ, ∃ K fat clear : ℕ, 0 < fat ∧ 0 < clear ∧
      ∀ gap outputHeight pad : ℕ, clear ≤ gap → a * M + gap ≤ outputHeight →
      let depth := a * M + gap
      let side := 2 * depth + 2 * gap + K * (a * M + M + gap)
      let outerSide := side + 2 * pad
      ∀ (start : ℤ) (height mesh : ℕ)
        (T E B : HalfOpenLatticeBox 2) (ambient old : HalfOpenLatticeBox 3)
        (q : Site 2) (y D R : ℤ) (reflected : Bool) (corner : Fin 2 → Bool),
      0 < mesh → fat ≤ mesh → fat ≤ height → depth ≤ height →
      T.IsNestedIn E → (∀ j, (mesh : ℤ) ≤ T.upper j - T.lower j) →
      (T.upper 0 ≤ q 0 ∨ q 0 + (mesh : ℤ) ≤ T.lower 0) →
      (∀ j, E.lower j < q j ∧ q j + (mesh : ℤ) < E.upper j) →
      (E.lower 1 ≤ y ∧ y + (mesh : ℤ) ≤ E.upper 1) →
      0 ≤ D → 0 ≤ R → (∀ j, |q j - T.lower j| ≤ D) → |y - T.lower 1| ≤ R →
      (∀ j, T.upper j - T.lower j + 2 * (D + R) < E.upper j - E.lower j) →
      (∀ j, E.lower j = (hull mesh T q y).lower j ∨ (fat : ℤ) ≤ (hull mesh T q y).lower j - E.lower j) →
      (∀ j, E.upper j = (hull mesh T q y).upper j ∨ (fat : ℤ) ≤ E.upper j - (hull mesh T q y).upper j) →
      HasRegularEndpoints B mesh T →
      (∀ j, RegularCutAt B mesh j (q j) ∧ RegularCutAt B mesh j (q j + (mesh : ℤ))) →
      (RegularCutAt B mesh 1 y ∧ RegularCutAt B mesh 1 (y + (mesh : ℤ))) →
      (∀ j, (outerSide : ℤ) ≤ E.upper j - E.lower j) →
      (∀ j, if corner j then E.lower j + (outerSide : ℤ) ≤ (hull mesh T q y).lower j
        else (hull mesh T q y).upper j + (outerSide : ℤ) ≤ E.upper j) →
      (∀ k ∈ TerminalEscapePartition.live mesh T q y, ∀ j,
        (fat : ℤ) ≤ (TerminalEscapePartition.primitive mesh T q y k).upper j -
          (TerminalEscapePartition.primitive mesh T q y k).lower j) →
      (tailPrismBox start height E).IsNestedIn ambient →
      old.IsNestedIn (tailPrismBox start height T) →
      (∀ j, (minimum : ℤ) ≤ old.upper j - old.lower j ∧ old.upper j - old.lower j ≤ (oldBound : ℤ)) →
      (∀ j, (old.lower j = (tailPrismBox start height T).lower j ∧
          (tailPrismBox start height T).lower j = ambient.lower j) ∨
        (clear : ℤ) ≤ old.lower j - (tailPrismBox start height T).lower j) →
      (∀ j, (old.upper j = (tailPrismBox start height T).upper j ∧
          (tailPrismBox start height T).upper j = ambient.upper j) ∨
        (clear : ℤ) ≤ (tailPrismBox start height T).upper j - old.upper j) →
      ∃ X : ExteriorReceiver P M a K gap (tailPrismBox start height E),
        X.source = nativeCapInsetCornerWindow start height depth side pad reflected corner E ∧
        X.axis = 0 ∧ X.reflected = reflected ∧ X.height = outputHeight ∧
        (∀ j : Fin 2, nativeCapInsetCornerAnchor E side pad corner j ≤ X.frame.frame.box.lower j.succ ∧
          X.frame.frame.box.upper j.succ ≤ nativeCapInsetCornerAnchor E side pad corner j + (side : ℤ)) ∧
        FiniteRegionTiling P (((tailPrismBox start height E).finsetCells \ old.finsetCells) ∪ X.output) ∧
        finiteRegionCharge P X.output = -finiteRegionCharge P
          ((tailPrismBox start height E).finsetCells \ old.finsetCells) := by
  classical
  obtain ⟨D₀, hD₀, fill⟩ := hP.exists_positivePhysicalWindowOutlet_three
  refine ⟨D₀, hD₀, fun M hM hDM => ?_⟩
  obtain ⟨minimum, hMinimum, fill⟩ := fill M hM hDM
  refine ⟨minimum, hMinimum, fun a hA haM oldBound => ?_⟩
  obtain ⟨K, fat, clear, hFat, hClear, fill⟩ :=
    fill a hA haM (7 + ((2 + 2 * 7) * (2 + 2 * 7)) ^ 3) oldBound
  refine ⟨K, fat, clear, hFat, hClear, ?_⟩
  intro gap outputHeight pad hGap hOutput depth side outerSide start height mesh T E B ambient old q y D R reflected corner
    hMesh hFM hFH hDH hT hTFat hX hQInside hyInside hD hR hQ hy hRoom
    hLowerGap hUpperGap hTGrid hQGrid hYGrid hEWidth hCorner hLive hAmbient hOld hOldWidth hLower hUpper
  have ha : 0 < a := hMinimum.trans_le hA
  have hDepth : 0 < depth := (Nat.mul_pos ha M.pos).trans_le (Nat.le_add_right _ _)
  have hSide : 0 < side := by dsimp [side]; omega
  have hOuterSide : 0 < outerSide := by dsimp [outerSide]; omega
  obtain ⟨A, hCount, src, dst, hNe, hSrc, hNest, hFace, hNormal, hLateral⟩ :=
    exists_enlargedNativePrismChart start height mesh fat depth outerSide T E B q y D R reflected corner
      hMesh hFat hOuterSide hFM hFH hDH hT hTFat hX hQInside hyInside hD hR hQ hy hRoom
      hLowerGap hUpperGap hTGrid hQGrid hYGrid hEWidth hCorner hLive
  let S := nativeCapInsetCornerWindow start height depth side pad reflected corner E
  have hSource : S.IsNestedIn (A.cell dst) :=
    nativeCapInsetCornerWindow_nested start height depth side pad reflected corner E (A.cell dst) hFace hNormal hLateral
  have hOldNest : old.IsNestedIn (A.cell src) := hSrc.symm ▸ hOld
  have hOldClear : A.HoleClear clear src old := by
    apply A.holeClear_of_ambient_margins (Int.natCast_pos.mpr hFat) ambient
      hAmbient.finsetCells_subset clear src old
    · simpa only [hSrc] using hLower
    · simpa only [hSrc] using hUpper
  have hSourceFace : if reflected then S.lower 0 = (tailPrismBox start height E).lower 0
      else S.upper 0 = (tailPrismBox start height E).upper 0 := by
    cases reflected <;> simp [S, nativeCapInsetCornerWindow, tailPrismBox]
  have hSourceDepth : ((a * M + gap : ℕ) : ℤ) ≤ S.upper 0 - S.lower 0 := by
    change (depth : ℤ) ≤ _
    rw [(nativeCapInsetCornerWindow_width start height depth side pad reflected corner E).1]
  have hSourceWidth (j : Fin 3) (hj : j ≠ 0) :
      2 * ((a * M + gap : ℕ) : ℤ) + 2 * (gap : ℤ) +
        ((K * (a * M + M + gap) : ℕ) : ℤ) ≤ S.upper j - S.lower j := by
    refine Fin.cases (fun h => False.elim (h rfl)) (fun k _ => ?_) j hj
    change _ ≤ nativeCapInsetCornerAnchor E side pad corner k + (side : ℤ) - nativeCapInsetCornerAnchor E side pad corner k
    have hs : (side : ℤ) = 2 * (depth : ℤ) + 2 * (gap : ℤ) + ((K * (a * M + M + gap) : ℕ) : ℤ) := by
      dsimp [side]
    dsimp only [depth] at hs
    omega
  obtain ⟨X, hSourceX, hAxis, hRef, hHeight, hFrame, hPositive, hCharge⟩ :=
    fill gap outputHeight hGap hOutput (tailPrismBox start height E) A src dst old S 0 reflected
      hNe hCount (Finset.Subset.refl _) hOldNest hOldWidth hOldClear hNest hSource hSourceFace
      hSourceDepth hSourceWidth
  refine ⟨X, hSourceX, hAxis, hRef, hHeight, ?_, hPositive, hCharge⟩
  intro j
  exact hFrame j.succ (Fin.succ_ne_zero j)

end ContinuousRectangleTilings
