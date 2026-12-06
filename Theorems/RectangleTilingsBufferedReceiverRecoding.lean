import Theorems.RectangleTilingsFixedReceiverBuffer

/-! Recode an unchanged old cap inventory after only a fixed inward buffer. -/

set_option autoImplicit false
set_option maxHeartbeats 3500000
noncomputable section

namespace ContinuousRectangleTilings

/-- The old cap data keeps its original separation `oldGap`, fixed
before all global counts. Only the second cell sees `lateGap`. -/
theorem TwoAxisCondition.exists_bufferedReceiverRecoding_three
    {P : Finset (Box 3)} (hP : TwoAxisCondition P) :
    ∃ D : ℕ, 0 < D ∧ ∀ (M : ℕ+) (_hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)),
      D ≤ (M : ℕ) → ∃ minimum : ℕ, 0 < minimum ∧
      ∀ a : ℕ, minimum ≤ a → Nat.ModEq (M : ℕ) a 1 →
      ∀ oldCount oldBound : ℕ, ∃ K oldFat oldClear : ℕ, 0 < oldFat ∧ 0 < oldClear ∧
      ∀ buffer oldGap : ℕ, oldFat ≤ buffer → oldClear ≤ buffer → oldClear ≤ oldGap →
      ∀ lateGap outputHeight : ℕ, oldClear ≤ lateGap → a * M + lateGap ≤ outputHeight →
      ∀ (receiver later : HalfOpenLatticeBox 3) (axis : Fin 3) (reflected : Bool)
        (oldN : ℕ) (old : Fin oldN → HalfOpenLatticeBox 3),
      oldN ≤ oldCount → receiver.lower axis ≤ receiver.upper axis →
      (∀ j ≠ axis, (oldFat : ℤ) ≤ receiver.upper j - receiver.lower j) →
      (∀ j, (oldFat : ℤ) ≤ later.upper j - later.lower j) →
      (if reflected then later.upper axis = (fixedReceiverBuffer receiver axis reflected buffer).lower axis
        else (fixedReceiverBuffer receiver axis reflected buffer).upper axis = later.lower axis) →
      (∀ j ≠ axis, later.lower j ≤ receiver.lower j ∧ receiver.upper j ≤ later.upper j) →
      (∀ p, (old p).IsNestedIn receiver) →
      (∀ p j, (minimum : ℤ) ≤ (old p).upper j - (old p).lower j ∧
        (old p).upper j - (old p).lower j ≤ (oldBound : ℤ)) →
      (∀ p j,
        ((old p).lower j = receiver.lower j ∨ (oldGap : ℤ) ≤ (old p).lower j - receiver.lower j) ∧
        ((old p).upper j = receiver.upper j ∨ (oldGap : ℤ) ≤ receiver.upper j - (old p).upper j)) →
      Pairwise (fun p q => (old p).SeparatedBy (old q) (oldGap : ℤ)) →
      ((a * M + lateGap : ℕ) : ℤ) ≤ later.upper axis - later.lower axis →
      (∀ j ≠ axis, 2 * ((a * M + lateGap : ℕ) : ℤ) + 2 * (lateGap : ℤ) +
        ((K * (a * M + M + lateGap) : ℕ) : ℤ) ≤ later.upper j - later.lower j) →
      ∃ X : ExteriorReceiver P M a K lateGap
          (receiverExtensionEnclosure (fixedReceiverBuffer receiver axis reflected buffer) later axis),
        X.source = later ∧ X.axis = axis ∧ X.reflected = reflected ∧ X.height = outputHeight ∧
        (∀ j ≠ axis, later.lower j ≤ X.frame.frame.box.lower j ∧ X.frame.frame.box.upper j ≤ later.upper j) ∧
        FiniteRegionTiling P
          ((((fixedReceiverBuffer receiver axis reflected buffer).finsetCells ∪ later.finsetCells) \
            Finset.univ.biUnion (fun p => (old p).finsetCells)) ∪ X.output) ∧
        finiteRegionCharge P X.output = -finiteRegionCharge P
          (((fixedReceiverBuffer receiver axis reflected buffer).finsetCells ∪ later.finsetCells) \
            Finset.univ.biUnion (fun p => (old p).finsetCells)) := by
  classical
  obtain ⟨D, hD, fill⟩ := hP.exists_fixedReceiverRecoding_three
  refine ⟨D, hD, fun M hM hDM => ?_⟩
  obtain ⟨minimum, hMin, fill⟩ := fill M hM hDM
  refine ⟨minimum, hMin, fun a hMinA haM oldCount oldBound => ?_⟩
  obtain ⟨K, fat, clear, hFat, hClear, fill⟩ := fill a hMinA haM oldCount oldBound
  refine ⟨K, fat, clear, hFat, hClear, ?_⟩
  intro buffer oldGap hBufferFat hBufferClear hOldGap lateGap outputHeight hLateGap hOutputHeight
    receiver later axis reflected oldN old hCount hOrder hTangentFat hLaterFat hMeet hTangent hOldNest
    hOldWidth hOldBoundary hOldSep hDepth hWidth
  have hBufferFatness := fixedReceiverBuffer_fat receiver axis reflected buffer fat
    hBufferFat hOrder hTangentFat
  have hBufferedOld (p : Fin oldN) := fixedReceiverBuffer_oldClear receiver (old p) axis reflected
    buffer oldGap clear hBufferClear hOldGap (hOldNest p) (hOldBoundary p)
  have hBufferedTangent (j : Fin 3) (hj : j ≠ axis) :
      later.lower j ≤ (fixedReceiverBuffer receiver axis reflected buffer).lower j ∧
        (fixedReceiverBuffer receiver axis reflected buffer).upper j ≤ later.upper j := by
    obtain ⟨hl, hu⟩ := (fixedReceiverBuffer_keeps_cap_face receiver axis reflected buffer).2 j hj
    rw [hl, hu]
    exact hTangent j hj
  have hSep : Pairwise fun p q => (old p).SeparatedBy (old q) (clear : ℤ) := by
    intro p q hpq
    have hg := Int.ofNat_le.mpr hOldGap
    obtain ⟨j, hj | hj⟩ := hOldSep hpq
    · exact ⟨j, Or.inl (by omega)⟩
    · exact ⟨j, Or.inr (by omega)⟩
  exact fill lateGap outputHeight hLateGap hOutputHeight
    (fixedReceiverBuffer receiver axis reflected buffer) later axis reflected oldN old hCount
    hBufferFatness hLaterFat hMeet hBufferedTangent (fun p => (hBufferedOld p).1) hOldWidth
    (fun p => (hBufferedOld p).2) hSep hDepth hWidth

end ContinuousRectangleTilings
