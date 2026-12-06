import Theorems.RectangleTilingsBufferedCapRecoding
import Theorems.RectangleTilingsProducerCollarInventory

/-! Recode the unchanged actual output of a bounded early producer.
The old holes are discovered from that packet; only its later receiver
sees the late separation and output height. -/

set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section

namespace ContinuousRectangleTilings

theorem TwoAxisCondition.exists_bufferedActualOutletRecoding_three
    {P : Finset (Box 3)} (hP : TwoAxisCondition P) :
    ∃ D : ℕ, 0 < D ∧ ∀ (M : ℕ+) (_hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)),
      D ≤ (M : ℕ) → ∃ minimum : ℕ, 0 < minimum ∧
      ∀ a : ℕ, minimum ≤ a → Nat.ModEq (M : ℕ) a 1 →
      ∀ oldCount : ℕ, ∃ K fat clear : ℕ, 0 < fat ∧ 0 < clear ∧
      ∀ {oldK oldGap : ℕ} (cap : HalfOpenLatticeBox 3)
        (oldX : ExteriorReceiver P M a oldK oldGap cap) (W : HalfOpenLatticeBox 2) (oldHeight : ℕ),
      oldX.packet.count ≤ oldCount → oldX.axis = 0 →
      a * M + oldGap ≤ oldX.height → oldX.height ≤ oldHeight → clear ≤ oldGap →
      (∀ j : Fin 2, W.lower j ≤ oldX.frame.frame.box.lower j.succ ∧
        oldX.frame.frame.box.upper j.succ ≤ W.upper j) →
      let receiver := tailPrismBox (oldX.sourceCollarStart oldHeight) oldHeight W
      (∀ j : Fin 2, (fat : ℤ) ≤ W.upper j - W.lower j) →
      ∀ buffer lateGap outputHeight : ℕ, fat ≤ buffer → clear ≤ buffer →
      clear ≤ lateGap → a * M + lateGap ≤ outputHeight →
      ∀ later : HalfOpenLatticeBox 3,
      (∀ j, (fat : ℤ) ≤ later.upper j - later.lower j) →
      (if oldX.reflected then later.upper 0 = (fixedReceiverBuffer receiver 0 oldX.reflected buffer).lower 0
        else (fixedReceiverBuffer receiver 0 oldX.reflected buffer).upper 0 = later.lower 0) →
      (∀ j : Fin 2, later.lower j.succ ≤ W.lower j ∧ W.upper j ≤ later.upper j.succ) →
      ((a * M + lateGap : ℕ) : ℤ) ≤ later.upper 0 - later.lower 0 →
      (∀ j : Fin 2, 2 * ((a * M + lateGap : ℕ) : ℤ) + 2 * (lateGap : ℤ) +
        ((K * (a * M + M + lateGap) : ℕ) : ℤ) ≤ later.upper j.succ - later.lower j.succ) →
      ∀ U : Finset (Site 3), U ⊆ cap.finsetCells →
      FiniteRegionTiling P (U ∪ oldX.output) → finiteRegionCharge P oldX.output = -finiteRegionCharge P U →
      ∃ X : ExteriorReceiver P M a K lateGap
          (receiverExtensionEnclosure (fixedReceiverBuffer receiver 0 oldX.reflected buffer) later 0),
        X.source = later ∧ X.axis = 0 ∧ X.reflected = oldX.reflected ∧ X.height = outputHeight ∧
        (∀ j : Fin 2, later.lower j.succ ≤ X.frame.frame.box.lower j.succ ∧
          X.frame.frame.box.upper j.succ ≤ later.upper j.succ) ∧
        FiniteRegionTiling P ((U ∪ ((fixedReceiverBuffer receiver 0 oldX.reflected buffer).finsetCells ∪ later.finsetCells)) ∪ X.output) ∧
        finiteRegionCharge P X.output = -finiteRegionCharge P
          (U ∪ ((fixedReceiverBuffer receiver 0 oldX.reflected buffer).finsetCells ∪ later.finsetCells)) := by
  classical
  obtain ⟨D, hD, fill⟩ := hP.exists_bufferedReceiverRecoding_three
  refine ⟨D, hD, fun M hM hDM => ?_⟩
  obtain ⟨minimum, hMin, fill⟩ := fill M hM hDM
  refine ⟨minimum, hMin, fun a ha haM oldCount => ?_⟩
  obtain ⟨K, fat, clear, hFat, hClear, fill⟩ := fill a ha haM oldCount (2 * (a * M))
  refine ⟨K, fat, clear, hFat, hClear, ?_⟩
  intro oldK oldGap cap oldX W oldHeight hCount hAxis hDepth hOutputHeight hOldGap hFrame receiver hW
    buffer lateGap outputHeight hBufferFat hBufferClear hLateGap hHeight later hLaterFat hMeet hTangent hLateDepth hLateWidth
    U hU hPositive hCharge
  have haPos : 0 < a := hMin.trans_le ha
  obtain ⟨H, hLiteral, hNested, hWidths, hLower, hUpper, hLateral, hSep⟩ :=
    oldX.exists_sourceCollarInventory haPos hAxis hDepth oldHeight oldGap hOutputHeight le_rfl W hFrame
  have hOldWidth (p : Fin oldX.packet.count) (j : Fin 3) :
      (minimum : ℤ) ≤ (H p).upper j - (H p).lower j ∧
        (H p).upper j - (H p).lower j ≤ ((2 * (a * M) : ℕ) : ℤ) :=
    ⟨(Int.ofNat_le.mpr ha).trans (hWidths p j).1, (hWidths p j).2⟩
  have hBoundary (p : Fin oldX.packet.count) (j : Fin 3) :
      ((H p).lower j = receiver.lower j ∨ (oldGap : ℤ) ≤ (H p).lower j - receiver.lower j) ∧
        ((H p).upper j = receiver.upper j ∨ (oldGap : ℤ) ≤ receiver.upper j - (H p).upper j) := by
    refine Fin.cases ?_ (fun k => ?_) j
    · exact ⟨hLower p, hUpper p⟩
    · exact ⟨Or.inr (hLateral p k).1, Or.inr (hLateral p k).2⟩
  have hReceiverOrder : receiver.lower 0 ≤ receiver.upper 0 := by
    change oldX.sourceCollarStart oldHeight ≤ oldX.sourceCollarStart oldHeight + (oldHeight : ℤ)
    omega
  have hReceiverTangent (j : Fin 3) (hj : j ≠ 0) : (fat : ℤ) ≤ receiver.upper j - receiver.lower j := by
    revert hj
    refine Fin.cases ?_ (fun k => ?_) j
    · intro hj; exact (hj rfl).elim
    · intro _; exact hW k
  have hTangent' (j : Fin 3) (hj : j ≠ 0) :
      later.lower j ≤ receiver.lower j ∧ receiver.upper j ≤ later.upper j := by
    revert hj
    refine Fin.cases ?_ (fun k => ?_) j
    · intro hj; exact (hj rfl).elim
    · intro _; exact hTangent k
  have hLateWidth' (j : Fin 3) (hj : j ≠ 0) :
      2 * ((a * M + lateGap : ℕ) : ℤ) + 2 * (lateGap : ℤ) +
        ((K * (a * M + M + lateGap) : ℕ) : ℤ) ≤ later.upper j - later.lower j := by
    revert hj
    refine Fin.cases ?_ (fun k => ?_) j
    · intro hj; exact (hj rfl).elim
    · intro _; exact hLateWidth k
  obtain ⟨X, hSource, hXAxis, hRef, hXHeight, hXFrame, hRecoder, hOutCharge⟩ :=
    fill buffer oldGap hBufferFat hBufferClear hOldGap lateGap outputHeight hLateGap hHeight
      receiver later 0 oldX.reflected oldX.packet.count H hCount hReceiverOrder hReceiverTangent hLaterFat hMeet
      hTangent' hNested hOldWidth hBoundary hSep hLateDepth hLateWidth'
  let old := fixedReceiverBuffer receiver 0 oldX.reflected buffer
  let body := old.finsetCells ∪ later.finsetCells
  have hReceiverAll (j) : receiver.lower j ≤ receiver.upper j := by
    refine Fin.cases hReceiverOrder (fun k => ?_) j
    have hw := hW k
    have hf : (0 : ℤ) < fat := Int.natCast_pos.mpr hFat
    change W.lower k ≤ W.upper k
    omega
  have hOldOrder (j) : old.lower j ≤ old.upper j := by
    have hf := fixedReceiverBuffer_fat receiver 0 oldX.reflected buffer fat hBufferFat hReceiverOrder hReceiverTangent j
    change (fat : ℤ) ≤ old.upper j - old.lower j at hf
    omega
  have hLaterOrder (j) : later.lower j ≤ later.upper j := by have hh := hLaterFat j; omega
  have hCapMeet : if oldX.reflected then old.upper 0 = cap.lower 0 else cap.upper 0 = old.lower 0 := by
    have hReceiverMeet : if oldX.reflected then receiver.upper 0 = cap.lower 0
        else cap.upper 0 = receiver.lower 0 := by
      cases hr : oldX.reflected <;>
        simp [receiver, ExteriorReceiver.sourceCollarStart, tailPrismBox, hr]
    have hKeep := (fixedReceiverBuffer_keeps_cap_face receiver 0 oldX.reflected buffer).1
    change (if oldX.reflected then old.upper 0 = receiver.upper 0 else old.lower 0 = receiver.lower 0) at hKeep
    cases hr : oldX.reflected <;>
      simp only [hr, Bool.false_eq_true, if_false, if_true] at hKeep hReceiverMeet ⊢ <;> omega
  have hBufferedTangent (j) (hj : j ≠ 0) : later.lower j ≤ old.lower j ∧ old.upper j ≤ later.upper j := by
    have hKeep := (fixedReceiverBuffer_keeps_cap_face receiver 0 oldX.reflected buffer).2 j hj
    change _ ≤ (fixedReceiverBuffer receiver 0 oldX.reflected buffer).lower j ∧
      (fixedReceiverBuffer receiver 0 oldX.reflected buffer).upper j ≤ _
    rw [hKeep.1, hKeep.2]
    exact hTangent' j hj
  have hDisjoint := cap_receiver_recoding_disjoint cap old later 0 oldX.reflected hOldOrder hLaterOrder
    hCapMeet hMeet hBufferedTangent X hXAxis hRef
  have hHoles : oldX.output ⊆ body := by
    rw [← hLiteral]
    intro u hu
    obtain ⟨p, _, hp⟩ := Finset.mem_biUnion.mp hu
    exact Finset.mem_union_left _ ((fixedReceiverBuffer_contains receiver 0 oldX.reflected buffer hReceiverAll).finsetCells_subset
      ((hNested p).finsetCells_subset hp))
  rw [hLiteral] at hRecoder hOutCharge
  refine ⟨X, hSource, hXAxis, hRef, hXHeight, (fun j => hXFrame j.succ (Fin.succ_ne_zero _)),
    FiniteRegionTiling.join_receiver_recoding U body oldX.output X.output hHoles
      (hDisjoint.1.mono_left hU) (hDisjoint.2.1.mono_left hU) hDisjoint.2.2 hPositive hRecoder, ?_⟩
  change finiteRegionCharge P X.output = -finiteRegionCharge P (U ∪ body)
  change finiteRegionCharge P X.output = -finiteRegionCharge P (body \ oldX.output) at hOutCharge
  rw [finiteRegionCharge_sdiff_of_subset _ _ _ hHoles, hCharge] at hOutCharge
  rw [finiteRegionCharge_union _ _ _ (hDisjoint.1.mono_left hU)]
  exact hOutCharge.trans (by ring)

end ContinuousRectangleTilings
