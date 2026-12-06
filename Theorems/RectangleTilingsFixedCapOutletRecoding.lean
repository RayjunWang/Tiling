import Theorems.RectangleTilingsBufferedCapRecoding
import Theorems.RectangleTilingsPhaseCapCellOutlet

/-! A fixed-depth positive cap source feeds a genuinely late separated receiver. -/

set_option autoImplicit false
set_option maxHeartbeats 4500000
noncomputable section

namespace ContinuousRectangleTilings

/-- The source cap depth is selected before every late gap or global
inventory count. The original cap packet is retained, buffered at fixed
cost, and positively recoded through a later deep cell. -/
theorem TwoAxisCondition.exists_fixedCapOutletRecoding_three
    {P : Finset (Box 3)} (hP : TwoAxisCondition P) :
    ∃ D : ℕ, 0 < D ∧ ∀ (M : ℕ+) (_hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)),
      D ≤ (M : ℕ) → ∃ minimum : ℕ, 0 < minimum ∧
      ∀ a : ℕ, minimum ≤ a → Nat.ModEq (M : ℕ) a 1 →
      ∃ K depth aperture oldFat oldClear : ℕ, 0 < depth ∧ 0 < oldFat ∧ 0 < oldClear ∧
      ∀ buffer : ℕ, oldFat ≤ buffer → oldClear ≤ buffer →
      ∀ lateGap outputHeight : ℕ, oldClear ≤ lateGap → a * M + lateGap ≤ outputHeight →
      ∀ (cap receiver later : HalfOpenLatticeBox 3) (axis : Fin 3) (reflected : Bool),
      (∀ j, (depth : ℤ) ≤ cap.upper j - cap.lower j) →
      (∀ j, (depth : ℤ) ≤ receiver.upper j - receiver.lower j) →
      (∀ j ≠ axis, (oldFat : ℤ) ≤ receiver.upper j - receiver.lower j) →
      (if reflected then receiver.upper axis = cap.lower axis else cap.upper axis = receiver.lower axis) →
      FatRectangularFaceAdjacent (aperture : ℤ) receiver cap →
      (∀ j, (oldFat : ℤ) ≤ later.upper j - later.lower j) →
      (if reflected then later.upper axis = (fixedReceiverBuffer receiver axis reflected buffer).lower axis
        else (fixedReceiverBuffer receiver axis reflected buffer).upper axis = later.lower axis) →
      (∀ j ≠ axis, later.lower j ≤ receiver.lower j ∧ receiver.upper j ≤ later.upper j) →
      ((a * M + lateGap : ℕ) : ℤ) ≤ later.upper axis - later.lower axis →
      (∀ j ≠ axis, 2 * ((a * M + lateGap : ℕ) : ℤ) + 2 * (lateGap : ℤ) +
        ((K * (a * M + M + lateGap) : ℕ) : ℤ) ≤ later.upper j - later.lower j) →
      ∃ X : ExteriorReceiver P M a K lateGap
          (receiverExtensionEnclosure (fixedReceiverBuffer receiver axis reflected buffer) later axis),
        X.source = later ∧ X.axis = axis ∧ X.reflected = reflected ∧ X.height = outputHeight ∧
        (∀ j ≠ axis, later.lower j ≤ X.frame.frame.box.lower j ∧ X.frame.frame.box.upper j ≤ later.upper j) ∧
        FiniteRegionTiling P
          ((cap.finsetCells ∪ ((fixedReceiverBuffer receiver axis reflected buffer).finsetCells ∪ later.finsetCells)) ∪ X.output) ∧
        finiteRegionCharge P X.output = -finiteRegionCharge P
          (cap.finsetCells ∪ ((fixedReceiverBuffer receiver axis reflected buffer).finsetCells ∪ later.finsetCells)) := by
  classical
  obtain ⟨D₁, hD₁, capInit⟩ := hP.exists_capCell_chargeOutlet_withFloors_three
  obtain ⟨D₂, hD₂, recInit⟩ := hP.exists_bufferedReceiverRecoding_three
  refine ⟨max D₁ D₂, hD₁.trans_le (le_max_left _ _), fun M hM hDM => ?_⟩
  obtain ⟨minCap, hMinCap, capInit⟩ := capInit M hM ((le_max_left _ _).trans hDM)
  obtain ⟨minRec, hMinRec, recInit⟩ := recInit M hM ((le_max_right _ _).trans hDM)
  refine ⟨max minCap minRec, hMinCap.trans_le (le_max_left _ _), fun a ha haM => ?_⟩
  have hCapA : minCap ≤ a := (le_max_left _ _).trans ha
  have hRecA : minRec ≤ a := (le_max_right _ _).trans ha
  obtain ⟨oldCount, capInit⟩ := capInit a hCapA haM
  obtain ⟨K, fat, clear, hFat, hClear, recInit⟩ := recInit a hRecA haM oldCount (2 * (a * M))
  obtain ⟨oldGap, depth, aperture, hOldGap, hDepth, capInit⟩ := capInit clear
  refine ⟨K, depth, aperture, fat, clear, hDepth, hFat, hClear, ?_⟩
  intro buffer hBufferFat hBufferClear lateGap outputHeight hLateGap hOutputHeight
    cap receiver later axis reflected hCapDepth hReceiverDepth hReceiverTangent hCapMeet hCapFace
    hLaterFat hLaterMeet hLaterTangent hLateDepth hLateWidth
  have hReceiverOrder (j) : receiver.lower j ≤ receiver.upper j := by
    have hh := hReceiverDepth j
    omega
  have hLaterOrder (j) : later.lower j ≤ later.upper j := by
    have hh := hLaterFat j
    omega
  have hCapReceiver : Disjoint cap.finsetCells receiver.finsetCells := by
    apply Finset.disjoint_left.mpr
    intro u hc hr
    have hc := (cap.mem_finsetCells_iff u).mp hc axis
    have hr := (receiver.mem_finsetCells_iff u).mp hr axis
    cases reflected <;> simp only [Bool.false_eq_true, if_false, if_true] at hCapMeet <;> omega
  obtain ⟨n, hn, ports, hIncident, _, _, hCapOutside, hCapPacket, hIncomingCharge,
    H, hLiteral, hNested, hWidths, hBoundary, hSeparated⟩ :=
    capInit cap receiver hCapDepth hReceiverDepth hCapReceiver hCapFace
  let packet := Finset.univ.biUnion fun p => (ports p).finsetCells
  let holes := Finset.univ.biUnion fun p => (H p).finsetCells
  have hHWidths (p : Fin n) (j : Fin 3) :
      (minRec : ℤ) ≤ (H p).upper j - (H p).lower j ∧
        (H p).upper j - (H p).lower j ≤ ((2 * (a * M) : ℕ) : ℤ) :=
    ⟨(Int.ofNat_le.mpr hRecA).trans (hWidths p j).1,
      by simpa only [Nat.cast_mul] using (hWidths p j).2⟩
  obtain ⟨X, hSource, hAxis, hReflected, hHeight, hFrame, hRecoder, hOutputCharge⟩ :=
    recInit buffer oldGap hBufferFat hBufferClear hOldGap lateGap outputHeight hLateGap hOutputHeight
      receiver later axis reflected n H hn (hReceiverOrder axis) hReceiverTangent hLaterFat hLaterMeet hLaterTangent
      hNested hHWidths hBoundary hSeparated hLateDepth hLateWidth
  have hPositive := FiniteRegionTiling.join_buffered_cap_receiver_recoding cap receiver later axis reflected buffer
    hReceiverOrder hLaterOrder hCapMeet hLaterMeet hLaterTangent packet holes hIncident hLiteral
    X hAxis hReflected hCapOutside hCapPacket hRecoder
  let oldCell := fixedReceiverBuffer receiver axis reflected buffer
  let body := oldCell.finsetCells ∪ later.finsetCells
  have hBufferedContains := fixedReceiverBuffer_contains receiver axis reflected buffer hReceiverOrder
  have hHoles : holes ⊆ body := by
    intro u hu
    obtain ⟨p, _, hp⟩ := Finset.mem_biUnion.mp hu
    exact Finset.mem_union_left _ (hBufferedContains.finsetCells_subset ((hNested p).finsetCells_subset hp))
  have hBufferedOrder (j) : oldCell.lower j ≤ oldCell.upper j := by
    have hh := fixedReceiverBuffer_fat receiver axis reflected buffer fat hBufferFat
      (hReceiverOrder axis) hReceiverTangent j
    change _ ≤ oldCell.upper j - oldCell.lower j at hh
    omega
  have hOldFace := (fixedReceiverBuffer_keeps_cap_face receiver axis reflected buffer).1
  have hBufferedMeet : if reflected then oldCell.upper axis = cap.lower axis
      else cap.upper axis = oldCell.lower axis := by
    cases reflected <;> simp only [Bool.false_eq_true, if_false, if_true] at hOldFace hCapMeet ⊢
    · exact hCapMeet.trans hOldFace.symm
    · exact hOldFace.trans hCapMeet
  have hBufferedTangent (j) (hj : j ≠ axis) : later.lower j ≤ oldCell.lower j ∧ oldCell.upper j ≤ later.upper j := by
    obtain ⟨hl, hu⟩ := (fixedReceiverBuffer_keeps_cap_face receiver axis reflected buffer).2 j hj
    change later.lower j ≤ (fixedReceiverBuffer receiver axis reflected buffer).lower j ∧
      (fixedReceiverBuffer receiver axis reflected buffer).upper j ≤ later.upper j
    rw [hl, hu]
    exact hLaterTangent j hj
  have hCapBody := (cap_receiver_recoding_disjoint cap oldCell later axis reflected hBufferedOrder hLaterOrder
    hBufferedMeet hLaterMeet hBufferedTangent X hAxis hReflected).1
  have hHolesCharge : finiteRegionCharge P holes = -finiteRegionCharge P cap.finsetCells :=
    (congrArg (finiteRegionCharge P) hLiteral).trans hIncomingCharge
  refine ⟨X, hSource, hAxis, hReflected, hHeight, hFrame, hPositive, ?_⟩
  change finiteRegionCharge P X.output = -finiteRegionCharge P (cap.finsetCells ∪ body)
  have hOut : finiteRegionCharge P X.output = -finiteRegionCharge P (body \ holes) := hOutputCharge
  rw [finiteRegionCharge_sdiff_of_subset _ _ _ hHoles, hHolesCharge] at hOut
  rw [finiteRegionCharge_union _ _ _ hCapBody]
  exact hOut.trans (by ring)

end ContinuousRectangleTilings
