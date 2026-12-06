import Theorems.RectangleTilingsReceiverWindowInventory
import Theorems.RectangleTilingsCentralReceiverExterior

/-! Read native outgoing packets in a chosen partial coarse window. -/

set_option autoImplicit false
set_option maxHeartbeats 2200000
noncomputable section

namespace ContinuousRectangleTilings.ExteriorReceiver

/-- The outgoing packet is unchanged. Only its actual frame must fit
in the coarse receiver cell; that cell may cover a strict subrectangle
of the native room's far face. -/
theorem exists_windowFragments {P : Finset (Box 3)} {M a K gap : ℕ}
    {R : HalfOpenLatticeBox 3} (X : ExteriorReceiver P M a K gap R) (ha : 0 < a)
    {fat : ℤ} {region : Finset (Site 3)} (A : ExteriorFatChart fat region)
    (hFat : 0 < fat) (v : Fin A.count)
    (hOmit : Disjoint region R.finsetCells) (hR : ∀ j, R.lower j < R.upper j)
    (hNormal : (A.cell v).lower X.axis ≤ X.receivingBox.lower X.axis ∧
      X.receivingBox.upper X.axis ≤ (A.cell v).upper X.axis)
    (hTangent : ∀ j ≠ X.axis, (A.cell v).lower j ≤ X.frame.frame.box.lower j ∧
      X.frame.frame.box.upper j ≤ (A.cell v).upper j)
    (hCover : ∀ j ≠ X.axis, R.lower j ≤ (A.cell v).lower j ∧ (A.cell v).upper j ≤ R.upper j)
    (hShared : if X.reflected then (A.cell v).upper X.axis = R.lower X.axis
      else (A.cell v).lower X.axis = R.upper X.axis)
    {clear : ℕ} (hClear : clear ≤ gap) :
    ∃ H : Fin X.packet.count → HalfOpenLatticeBox 3,
      (Finset.univ.biUnion fun p => (H p).finsetCells) = X.output ∧
      (∀ p, (H p).IsNestedIn (A.cell v)) ∧
      (∀ p j, (a : ℤ) ≤ (H p).upper j - (H p).lower j ∧
        (H p).upper j - (H p).lower j ≤ 2 * ((a * M : ℕ) : ℤ)) ∧
      (∀ p, A.HoleClear clear v (H p)) ∧
      Pairwise (fun p r => (H p).SeparatedBy (H r) (clear : ℤ)) := by
  have hA := X.frame_axis
  have hF := X.frame_level
  have hl := R.farLayerBox_normal_lower X.axis X.reflected X.height
  have hu := R.farLayerBox_normal_upper X.axis X.reflected X.height
  change X.receivingBox.lower X.axis = _ at hl
  change X.receivingBox.upper X.axis = _ at hu
  have hHeight : (0 : ℤ) < (X.height : ℤ) := Int.natCast_pos.mpr X.height_pos
  have hPos : X.receivingBox.lower X.axis < X.receivingBox.upper X.axis := by
    cases h : X.reflected <;> simp [h] at hl hu <;> omega
  have hClosed := A.closedFace_of_full_obstacle hFat v R X.axis X.reflected hOmit hR hCover hShared
  refine X.packet.exists_closedFaceWindowInventory X.frame ha A v X.reflected hClear
    ?_ ?_ ?_ ?_ (hA.symm ▸ hClosed) ?_
  · change (A.cell v).lower X.frame.frame.axis ≤ X.receivingBox.lower X.frame.frame.axis ∧
      X.receivingBox.upper X.frame.frame.axis ≤ (A.cell v).upper X.frame.frame.axis
    rwa [hA]
  · intro j hj
    exact hTangent j (hA ▸ hj)
  · change X.frame.frame.level = if X.reflected then X.receivingBox.upper X.frame.frame.axis
      else X.receivingBox.lower X.frame.frame.axis
    rw [hA]
    by_cases h : X.reflected = true
    · simp only [if_pos h] at hu hF ⊢
      exact hF.trans hu.symm
    · simp only [if_neg h] at hl hF ⊢
      exact hF.trans hl.symm
  · change if X.reflected then X.receivingBox.upper X.frame.frame.axis = (A.cell v).upper X.frame.frame.axis
      else X.receivingBox.lower X.frame.frame.axis = (A.cell v).lower X.frame.frame.axis
    rw [hA]
    by_cases h : X.reflected = true
    · simp only [if_pos h] at hu hShared ⊢
      exact hu.trans hShared.symm
    · simp only [if_neg h] at hl hShared ⊢
      exact hl.trans hShared.symm
  · change X.receivingBox.lower X.frame.frame.axis < X.receivingBox.upper X.frame.frame.axis
    rwa [hA]

end ContinuousRectangleTilings.ExteriorReceiver
