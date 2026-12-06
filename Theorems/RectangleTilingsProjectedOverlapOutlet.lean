import Theorems.RectangleTilingsProjectedWindowOutlet
import Theorems.RectangleTilingsEmittingSubwindow

/-! Discover a wide emitting source after the actual coarse receiver is known. -/

set_option autoImplicit false
set_option maxHeartbeats 3000000
noncomputable section

namespace ContinuousRectangleTilings

def projectedOutletWindowWidth (M a K gap : ℕ) : ℕ :=
  2 * (a * M + gap) + 2 * gap + K * (a * M + M + gap)

/-- The native chart has fixed early fatness and count. The late coarse
window supplies enough transverse overlap to discover an emitting
subbox, rather than assuming that a previously chosen outlet fits. -/
theorem TwoAxisCondition.exists_positiveProjectedOverlapOutlet_three
    {P : Finset (Box 3)} (hP : TwoAxisCondition P) :
    ∃ D : ℕ, 0 < D ∧ ∀ (M : ℕ+) (_hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)),
      D ≤ (M : ℕ) → ∃ minimum : ℕ, 0 < minimum ∧
      ∀ a : ℕ, minimum ≤ a → Nat.ModEq (M : ℕ) a 1 →
      ∀ N : ℕ, ∃ K fat clear : ℕ, 0 < fat ∧ 0 < clear ∧
      ∀ gap height : ℕ, clear ≤ gap → a * M + gap ≤ height →
      ∀ {U : Finset (Site 3)} (R : HalfOpenLatticeBox 3) (A : ExteriorFatChart fat U)
        (freeWindow receiver : HalfOpenLatticeBox 3) (i : Fin 3) (reflected : Bool),
      A.count ≤ N → U ⊆ R.finsetCells → freeWindow.IsNestedIn R →
      (∀ j, freeWindow.lower j < freeWindow.upper j) →
      (if reflected then freeWindow.lower i = R.lower i else freeWindow.upper i = R.upper i) →
      (∀ x ∈ freeWindow.finsetCells, (if reflected then x i = R.lower i else x i + 1 = R.upper i) → x ∈ U) →
      (∀ v, (if reflected then (A.cell v).lower i = R.lower i else (A.cell v).upper i = R.upper i) →
        ((a * M + gap : ℕ) : ℤ) ≤ (A.cell v).upper i - (A.cell v).lower i) →
      (∀ j ≠ i, (((A.count * projectedOutletWindowWidth M a K gap : ℕ) : ℤ)) <
        min (freeWindow.upper j) (receiver.upper j) - max (freeWindow.lower j) (receiver.lower j)) →
      ∃ X : ExteriorReceiver P M a K gap R,
        X.axis = i ∧ X.reflected = reflected ∧ X.height = height ∧
        (∀ j ≠ i, receiver.lower j ≤ X.frame.frame.box.lower j ∧
          X.frame.frame.box.upper j ≤ receiver.upper j) ∧
        FiniteRegionTiling P (U ∪ X.output) ∧ finiteRegionCharge P X.output = -finiteRegionCharge P U := by
  obtain ⟨D, hD, outlet⟩ := hP.exists_positiveProjectedWindowOutlet_three
  refine ⟨D, hD, fun M hM hDM => ?_⟩
  obtain ⟨minimum, hMin, outlet⟩ := outlet M hM hDM
  refine ⟨minimum, hMin, fun a hMinA haM N => ?_⟩
  obtain ⟨K, fat, clear, hFat, hClear, outlet⟩ := outlet a hMinA haM N
  refine ⟨K, fat, clear, hFat, hClear, ?_⟩
  intro gap height hGap hHeight U R A freeWindow receiver i reflected hN hSub hFreeNest hFreePos hFreeFace
    hFree hNormalRoom hOverlap
  obtain ⟨v, S, hNested, hFace, hNormalWidth, hWidth, hTangent⟩ :=
    A.exists_emittingSubwindow (projectedOutletWindowWidth M a K gap) R freeWindow receiver i reflected
      hFat hSub hFreeNest hFreePos hFreeFace hOverlap hFree
  have hCellPos (j : Fin 3) : (A.cell v).lower j < (A.cell v).upper j := by
    have hh := A.width v j
    have hf : (0 : ℤ) < fat := Int.natCast_pos.mpr hFat
    omega
  have hCellR : (A.cell v).IsNestedIn R := by
    intro j
    have hh := HalfOpenLatticeBox.endpoint_bounds_of_finset_subset hCellPos ((A.cell_subset v).trans hSub) j
    exact ⟨hh.1, (hCellPos j).le, hh.2⟩
  have hHostFace : if reflected then (A.cell v).lower i = R.lower i
      else (A.cell v).upper i = R.upper i := by
    have hn := hNested i
    cases reflected <;> simp only [Bool.false_eq_true, if_false, if_true] at hFace ⊢ <;> omega
  have hDepth : ((a * M + gap : ℕ) : ℤ) ≤ S.upper i - S.lower i := by
    rw [hNormalWidth]
    exact hNormalRoom v hHostFace
  obtain ⟨X, hSource, hAxis, hReflected, hHeightX, hFrame, hPositive, hCharge⟩ :=
    outlet gap height hGap hHeight R A v S i reflected hN hSub hCellR hNested hFace hDepth
      (fun j hj => by
        simpa only [projectedOutletWindowWidth, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
          using hWidth j hj)
  exact ⟨X, hAxis, hReflected, hHeightX, fun j hj =>
    ⟨(hTangent j hj).1.trans (hFrame j hj).1, (hFrame j hj).2.trans (hTangent j hj).2⟩,
    hPositive, hCharge⟩

end ContinuousRectangleTilings
