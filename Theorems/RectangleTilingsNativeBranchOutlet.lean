import Theorems.RectangleTilingsNativePathChart
import Theorems.RectangleTilingsProjectedWindowOutlet

/-! Feed a count-independent native inner branch into a later regular cap. -/
set_option autoImplicit false
set_option maxHeartbeats 2400000
noncomputable section

namespace ContinuousRectangleTilings

/-- The fixed F/G input and its seven literal path bricks can be
positively filled over the auxiliary palette together with an outgoing
packet in a prescribed far subwindow. This keeps the early native
clearance independent of the size of the receiving network. -/
theorem TwoAxisCondition.exists_positiveNativeBranchOutlet_three
    {H : Finset (Box 3)} (hH : TwoAxisCondition H) :
    ∃ D : ℕ, 0 < D ∧ ∀ (M : ℕ+) (_hM : ∀ R ∈ H, ∀ j, (R j : ℕ) ∣ (M : ℕ)),
      D ≤ (M : ℕ) → ∃ minimum : ℕ, 0 < minimum ∧
      ∀ a : ℕ, minimum ≤ a → Nat.ModEq (M : ℕ) a 1 →
      ∃ K fat clear : ℕ, 0 < fat ∧ 0 < clear ∧
      ∀ gap depth : ℕ, clear ≤ gap → a * M + gap ≤ depth →
      ∀ {input path : Finset (Site 3)} (C : ExteriorFatChart fat path) (first last : Fin C.count)
        (_A : CohortInputBoxChart fat input (C.cell first)) (R S : HalfOpenLatticeBox 3)
        (i : Fin 3) (reflected : Bool),
      C.count ≤ 7 → Disjoint input path → input ∪ path ⊆ R.finsetCells →
      (C.cell last).IsNestedIn R → S.IsNestedIn (C.cell last) →
      (if reflected then S.lower i = R.lower i else S.upper i = R.upper i) →
      ((a * M + gap : ℕ) : ℤ) ≤ S.upper i - S.lower i →
      (∀ j ≠ i, 2 * ((a * M + gap : ℕ) : ℤ) + 2 * (gap : ℤ) +
        ((K * (a * M + M + gap) : ℕ) : ℤ) ≤ S.upper j - S.lower j) →
      ∃ X : ExteriorReceiver H M a K gap R,
        X.source = S ∧ X.axis = i ∧ X.reflected = reflected ∧ X.height = depth ∧
        (∀ j ≠ i, S.lower j ≤ X.frame.frame.box.lower j ∧ X.frame.frame.box.upper j ≤ S.upper j) ∧
        FiniteRegionTiling H ((input ∪ path) ∪ X.output) ∧
        finiteRegionCharge H X.output = -finiteRegionCharge H (input ∪ path) := by
  obtain ⟨D, hD, fill⟩ := hH.exists_positiveProjectedWindowOutlet_three
  refine ⟨D, hD, fun M hM hDM => ?_⟩
  obtain ⟨minimum, hMin, fill⟩ := fill M hM hDM
  refine ⟨minimum, hMin, fun a ha hMod => ?_⟩
  obtain ⟨K, fat, clear, hFat, hClear, fill⟩ := fill a ha hMod 9
  refine ⟨K, fat, clear, hFat, hClear, ?_⟩
  intro gap depth hGap hD' input path C first last A R S i reflected hCount hDis hSub hNest hS
    hFace hSD hSW
  obtain ⟨B, hB, v, hv⟩ := A.attach_nativePath C first last hDis
  have hCountB : B.count ≤ 9 := by have := A.count_le; omega
  exact fill gap depth hGap hD' R B v S i reflected hCountB hSub (hv.symm ▸ hNest) (hv.symm ▸ hS)
    hFace hSD hSW

end ContinuousRectangleTilings
