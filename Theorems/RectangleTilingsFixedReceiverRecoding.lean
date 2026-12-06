import Theorems.RectangleTilingsTwoCellReceiverGeometry

/-! Fixed-depth cap receivers positively recode into later separated outlets. -/

set_option autoImplicit false
set_option maxHeartbeats 4000000
noncomputable section

namespace ContinuousRectangleTilings

/-- Only the face toward the later receiver needs an interior margin.
All other original faces may retain literal contact. -/
def FixedReceiverOldClear (clear : ℕ) (receiver : HalfOpenLatticeBox 3)
    (axis : Fin 3) (reflected : Bool) (H : HalfOpenLatticeBox 3) : Prop :=
  ∀ j,
    ((H.lower j = receiver.lower j ∧ (j ≠ axis ∨ reflected = false)) ∨
      (clear : ℤ) ≤ H.lower j - receiver.lower j) ∧
    ((H.upper j = receiver.upper j ∧ (j ≠ axis ∨ reflected = true)) ∨
      (clear : ℤ) ≤ receiver.upper j - H.upper j)

/-- All constraints on the old cell are chosen before `lateGap`.
The later cell alone supplies the late outgoing packet width and depth.
The old finite fragment inventory and the shared cut are unchanged. -/
theorem TwoAxisCondition.exists_fixedReceiverRecoding_three
    {P : Finset (Box 3)} (hP : TwoAxisCondition P) :
    ∃ D : ℕ, 0 < D ∧ ∀ (M : ℕ+) (_hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)),
      D ≤ (M : ℕ) → ∃ minimum : ℕ, 0 < minimum ∧
      ∀ a : ℕ, minimum ≤ a → Nat.ModEq (M : ℕ) a 1 →
      ∀ oldCount oldBound : ℕ, ∃ K oldFat oldClear : ℕ, 0 < oldFat ∧ 0 < oldClear ∧
      ∀ lateGap outputHeight : ℕ, oldClear ≤ lateGap → a * M + lateGap ≤ outputHeight →
      ∀ (oldCell laterCell : HalfOpenLatticeBox 3) (axis : Fin 3) (reflected : Bool)
        (oldN : ℕ) (old : Fin oldN → HalfOpenLatticeBox 3),
      oldN ≤ oldCount →
      (∀ j, (oldFat : ℤ) ≤ oldCell.upper j - oldCell.lower j) →
      (∀ j, (oldFat : ℤ) ≤ laterCell.upper j - laterCell.lower j) →
      (if reflected then laterCell.upper axis = oldCell.lower axis
        else oldCell.upper axis = laterCell.lower axis) →
      (∀ j ≠ axis, laterCell.lower j ≤ oldCell.lower j ∧ oldCell.upper j ≤ laterCell.upper j) →
      (∀ p, (old p).IsNestedIn oldCell) →
      (∀ p j, (minimum : ℤ) ≤ (old p).upper j - (old p).lower j ∧
        (old p).upper j - (old p).lower j ≤ (oldBound : ℤ)) →
      (∀ p, FixedReceiverOldClear oldClear oldCell axis reflected (old p)) →
      Pairwise (fun p q => (old p).SeparatedBy (old q) (oldClear : ℤ)) →
      ((a * M + lateGap : ℕ) : ℤ) ≤ laterCell.upper axis - laterCell.lower axis →
      (∀ j ≠ axis, 2 * ((a * M + lateGap : ℕ) : ℤ) + 2 * (lateGap : ℤ) +
        ((K * (a * M + M + lateGap) : ℕ) : ℤ) ≤ laterCell.upper j - laterCell.lower j) →
      ∃ X : ExteriorReceiver P M a K lateGap (receiverExtensionEnclosure oldCell laterCell axis),
        X.source = laterCell ∧ X.axis = axis ∧ X.reflected = reflected ∧ X.height = outputHeight ∧
        (∀ j ≠ axis, laterCell.lower j ≤ X.frame.frame.box.lower j ∧
          X.frame.frame.box.upper j ≤ laterCell.upper j) ∧
        FiniteRegionTiling P
          (((oldCell.finsetCells ∪ laterCell.finsetCells) \
            Finset.univ.biUnion (fun p => (old p).finsetCells)) ∪ X.output) ∧
        finiteRegionCharge P X.output = -finiteRegionCharge P
          ((oldCell.finsetCells ∪ laterCell.finsetCells) \
            Finset.univ.biUnion (fun p => (old p).finsetCells)) := by
  classical
  obtain ⟨D, hD, fill⟩ := hP.exists_positiveFinitePhysicalWindowOutlet_three
  refine ⟨D, hD, fun M hM hDM => ?_⟩
  obtain ⟨minimum, hMin, fill⟩ := fill M hM hDM
  refine ⟨minimum, hMin, fun a hMinA haM oldCount oldBound => ?_⟩
  obtain ⟨K, fat, clear, hFat, hClear, fill⟩ := fill a hMinA haM 2 oldCount oldBound
  refine ⟨K, fat, clear, hFat, hClear, ?_⟩
  intro lateGap outputHeight hLateGap hOutputHeight oldCell laterCell axis reflected oldN old hOldCount
    hOldFat hLaterFat hMeet hTangent hOldNest hOldWidth hOldMargin hOldPair hDepth hWidth
  have hOldOrder (j) : oldCell.lower j ≤ oldCell.upper j := by
    have hh := hOldFat j
    omega
  have hLaterOrder (j) : laterCell.lower j ≤ laterCell.upper j := by
    have hh := hLaterFat j
    omega
  obtain ⟨A, oldMark, laterMark, hCount, hNe, hOldCell, hLaterCell, hLowerClosed, hUpperClosed⟩ :=
    exists_twoCellReceiverChart fat hFat oldCell laterCell axis reflected hOldFat hLaterFat hMeet hTangent
  obtain ⟨hOldEnclosure, hLaterEnclosure, hFar⟩ :=
    receiverExtensionEnclosure_geometry oldCell laterCell axis reflected hOldOrder hLaterOrder hMeet hTangent
  have hInside : oldCell.finsetCells ∪ laterCell.finsetCells ⊆
      (receiverExtensionEnclosure oldCell laterCell axis).finsetCells :=
    Finset.union_subset hOldEnclosure.finsetCells_subset hLaterEnclosure.finsetCells_subset
  have hPhysicalNest (p) : (old p).IsNestedIn (A.cell oldMark) := by
    rw [hOldCell]
    exact hOldNest p
  have hPhysicalClear (p) : A.HoleClear clear oldMark (old p) := by
    intro j
    change (((old p).lower j = (A.cell oldMark).lower j ∧ A.closedFace oldMark j false) ∨ _) ∧
      (((old p).upper j = (A.cell oldMark).upper j ∧ A.closedFace oldMark j true) ∨ _)
    rw [hOldCell]
    constructor
    · rcases (hOldMargin p j).1 with ⟨he, hc⟩ | hm
      · exact Or.inl ⟨he, hLowerClosed j hc⟩
      · exact Or.inr hm
    · rcases (hOldMargin p j).2 with ⟨he, hc⟩ | hm
      · exact Or.inl ⟨he, hUpperClosed j hc⟩
      · exact Or.inr hm
  have hSourceIn : laterCell.IsNestedIn (A.cell laterMark) := by
    rw [hLaterCell]
    exact fun j => ⟨le_rfl, hLaterOrder j, le_rfl⟩
  have hTargetEnclosure : (A.cell laterMark).IsNestedIn (receiverExtensionEnclosure oldCell laterCell axis) := by
    rw [hLaterCell]
    exact hLaterEnclosure
  exact fill lateGap outputHeight hLateGap hOutputHeight
    (receiverExtensionEnclosure oldCell laterCell axis) A oldMark laterMark oldN old laterCell axis reflected
    hNe hOldCount hCount.le hInside hPhysicalNest hOldWidth hPhysicalClear hOldPair
    hTargetEnclosure hSourceIn hFar hDepth hWidth

end ContinuousRectangleTilings
