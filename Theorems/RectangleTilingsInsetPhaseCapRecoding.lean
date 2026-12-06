import Theorems.RectangleTilingsInsetPhaseCapPackets
import Theorems.RectangleTilingsBufferedActualOutletRecoding
import Theorems.RectangleTilingsPrivateCapProducerGeometry

/-! A positive early corner packet is absorbed by its own fixed narrow
receiver and buffer. The later box may then use the large packet gap that
the central bulk needs. These are the actual three successive regions. -/

set_option autoImplicit false
set_option maxHeartbeats 5800000
noncomputable section

namespace ContinuousRectangleTilings

theorem TwoAxisCondition.exists_recodedInsetPhaseCapCorner_three {P : Finset (Box 3)}
    (hP : TwoAxisCondition P) :
    ∃ D : ℕ, 0 < D ∧
    ∀ (M : ℕ+) (_hM : ∀ T ∈ P, ∀ j, (T j : ℕ) ∣ (M : ℕ)), D ≤ (M : ℕ) →
    ∃ minimum : ℕ, 0 < minimum ∧
    ∀ a : ℕ, minimum ≤ a → Nat.ModEq (M : ℕ) a 1 →
    ∃ K depth faceWidth oldHeight buffer fat clear : ℕ,
      0 < depth ∧ 0 < faceWidth ∧ 0 < oldHeight ∧ 0 < buffer ∧ 0 < fat ∧ 0 < clear ∧
      (M : ℕ) ∣ oldHeight ∧ (M : ℕ) ∣ buffer ∧
    ∀ lateGap outputHeight : ℕ, clear ≤ lateGap → a * (M : ℕ) + lateGap ≤ outputHeight →
    ∀ (C F W : HalfOpenLatticeBox 2) (cut : ℤ) (capHeight lateHeight : ℕ) (upper : Bool),
      F.IsNestedIn C → F.IsNestedIn W → depth ≤ capHeight →
      (∀ j, (faceWidth : ℤ) ≤ F.upper j - F.lower j) →
      (∀ j, ((max fat (projectedOutletWindowWidth M a K lateGap) : ℕ) : ℤ) ≤ W.upper j - W.lower j) →
      max fat (a * (M : ℕ) + lateGap) ≤ lateHeight →
      let cap := inwardCapPrism cut capHeight (!upper) C
      let receiver := inwardCapPrism cut oldHeight upper F
      let early := fixedReceiverBuffer receiver 0 upper buffer
      let later := inwardCapLater cut oldHeight buffer lateHeight upper W
      let host := receiverExtensionEnclosure early later 0
      let body := cap.finsetCells ∪ (early.finsetCells ∪ later.finsetCells)
      ∃ X : ExteriorReceiver P M a K lateGap host,
        X.source = later ∧ X.axis = 0 ∧ X.reflected = upper ∧ X.height = outputHeight ∧
        (∀ j : Fin 2, W.lower j ≤ X.frame.frame.box.lower j.succ ∧ X.frame.frame.box.upper j.succ ≤ W.upper j) ∧
        FiniteRegionTiling P (body ∪ X.output) ∧
        finiteRegionCharge P X.output = -finiteRegionCharge P body := by
  obtain ⟨Dp, hDp, packet⟩ := hP.exists_insetPhaseCapPackets_three
  obtain ⟨Dr, _, recode⟩ := hP.exists_bufferedActualOutletRecoding_three
  refine ⟨max Dp Dr, hDp.trans_le (le_max_left _ _), ?_⟩
  intro M hM hD
  obtain ⟨mp, hmp, packet⟩ := packet M hM ((le_max_left _ _).trans hD)
  obtain ⟨mr, _, recode⟩ := recode M hM ((le_max_right _ _).trans hD)
  refine ⟨max mp mr, hmp.trans_le (le_max_left _ _), ?_⟩
  intro a ha haM
  have hp : mp ≤ a := (le_max_left _ _).trans ha
  obtain ⟨oldK, oldFat, oldClear, _, _, packet⟩ := packet a hp haM
  obtain ⟨K, fat, clear, hFat, hClear, recode⟩ :=
    recode a ((le_max_right _ _).trans ha) haM oldK
  let oldGap := max oldClear clear
  let oldDepth := a * (M : ℕ) + oldGap
  let oldHeight := oldDepth * (M : ℕ)
  let buffer := max fat clear * (M : ℕ)
  let depth := max oldFat oldDepth
  let faceWidth := max fat (max oldFat (projectedOutletWindowWidth M a oldK oldGap))
  have hPos : 0 < oldDepth := (Nat.mul_pos (hmp.trans_le hp) M.pos).trans_le (Nat.le_add_right _ _)
  have hOldHeight : oldDepth ≤ oldHeight := Nat.le_mul_of_pos_right _ M.pos
  have hBuffer : max fat clear ≤ buffer := Nat.le_mul_of_pos_right _ M.pos
  refine ⟨K, depth, faceWidth, oldHeight, buffer, fat, clear, hPos.trans_le (le_max_right _ _),
    hFat.trans_le (le_max_left _ _), hPos.trans_le hOldHeight, hFat.trans_le ((le_max_left _ _).trans hBuffer),
    hFat, hClear, dvd_mul_left _ _, dvd_mul_left _ _, ?_⟩
  intro lateGap outputHeight hLateGap hOutput C F W cut capHeight lateHeight upper
    hFC hFW hCap hF hW hLateHeight cap receiver early later host body
  let start := if upper then cut else cut - (capHeight : ℤ)
  have hStart : tailPrismBox start capHeight C = cap := by
    cases upper <;> rfl
  have hOldWidth (j : Fin 2) : ((max oldFat (projectedOutletWindowWidth M a oldK oldGap) : ℕ) : ℤ) ≤
      F.upper j - F.lower j := (Int.ofNat_le.mpr (le_max_right _ _)).trans (hF j)
  have hOld : ∃ oldX : ExteriorReceiver P M a oldK oldGap cap,
      oldX.axis = 0 ∧ oldX.reflected = upper ∧ oldX.height = oldHeight ∧
      (∀ j : Fin 2, F.lower j ≤ oldX.frame.frame.box.lower j.succ ∧ oldX.frame.frame.box.upper j.succ ≤ F.upper j) ∧
      FiniteRegionTiling P (cap.finsetCells ∪ oldX.output) ∧
      finiteRegionCharge P oldX.output = -finiteRegionCharge P cap.finsetCells := by
    rw [← hStart]
    obtain ⟨X, _, hAxis, hRef, hH, _, hFrame, hPositive, hCharge⟩ :=
      packet oldGap oldHeight (le_max_left _ _) hOldHeight C F start capHeight upper hFC hCap hOldWidth
    exact ⟨X, hAxis, hRef, hH, hFrame, hPositive, hCharge⟩
  obtain ⟨oldX, hAxis, hRef, hH, hFrame, hPositive, hCharge⟩ := hOld
  have hPast : tailPrismBox (oldX.sourceCollarStart oldHeight) oldHeight F = receiver := by
    cases upper <;> simp [hRef, ExteriorReceiver.sourceCollarStart, cap, receiver, inwardCapPrism, tailPrismBox]
  have hLaterFat (j : Fin 3) : (fat : ℤ) ≤ later.upper j - later.lower j := by
    refine Fin.cases ?_ (fun k => ?_) j
    · simpa [later, inwardCapLater, inwardCapPrism, tailPrismBox]
        using (Int.ofNat_le.mpr ((le_max_left _ _).trans hLateHeight))
    · exact (Int.ofNat_le.mpr (le_max_left _ _)).trans (hW k)
  have hDepth : ((a * (M : ℕ) + lateGap : ℕ) : ℤ) ≤ later.upper 0 - later.lower 0 := by
    simpa [later, inwardCapLater, inwardCapPrism, tailPrismBox]
      using (Int.ofNat_le.mpr ((le_max_right _ _).trans hLateHeight))
  have hLateWidth (j : Fin 2) :
      2 * ((a * M + lateGap : ℕ) : ℤ) + 2 * (lateGap : ℤ) + ((K * (a * M + M + lateGap) : ℕ) : ℤ) ≤
        later.upper j.succ - later.lower j.succ := by
    change _ ≤ W.upper j - W.lower j
    have hl := (Int.ofNat_le.mpr (le_max_right fat (projectedOutletWindowWidth M a K lateGap))).trans (hW j)
    simpa only [projectedOutletWindowWidth, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] using hl
  have hMatch : if oldX.reflected then
        later.upper 0 = (fixedReceiverBuffer (tailPrismBox (oldX.sourceCollarStart oldHeight) oldHeight F)
          0 oldX.reflected buffer).lower 0
      else (fixedReceiverBuffer (tailPrismBox (oldX.sourceCollarStart oldHeight) oldHeight F)
          0 oldX.reflected buffer).upper 0 = later.lower 0 := by
    rw [hPast, hRef]
    change if upper then later.upper 0 = early.lower 0 else early.upper 0 = later.lower 0
    dsimp only [early, receiver]
    rw [inwardCapPrism_buffer]
    cases upper <;> simp [later, inwardCapLater, inwardCapPrism, tailPrismBox, Nat.cast_add] <;> ring
  have hTangent (j : Fin 2) : later.lower j.succ ≤ F.lower j ∧ F.upper j ≤ later.upper j.succ :=
    ⟨(hFW j).1, (hFW j).2.2⟩
  have result := recode cap oldX F oldHeight oldX.packet.count_le hAxis
    (by rw [hH]; exact hOldHeight) (le_of_eq hH) (le_max_right _ _)
    hFrame (fun j => (Int.ofNat_le.mpr (le_max_left _ _)).trans (hF j))
    buffer lateGap outputHeight ((le_max_left _ _).trans hBuffer) ((le_max_right _ _).trans hBuffer)
    hLateGap hOutput later hLaterFat hMatch hTangent hDepth hLateWidth
    cap.finsetCells (fun _ h => h) hPositive hCharge
  change ∃ X : ExteriorReceiver P M a K lateGap
      (receiverExtensionEnclosure
        (fixedReceiverBuffer (tailPrismBox (oldX.sourceCollarStart oldHeight) oldHeight F)
          0 oldX.reflected buffer) later 0), _ at result
  have hHost : (receiverExtensionEnclosure
      (fixedReceiverBuffer (tailPrismBox (oldX.sourceCollarStart oldHeight) oldHeight F)
        0 oldX.reflected buffer) later 0) = host := by
    rw [hPast, hRef]
  rw [hHost] at result
  simpa only [hPast, hRef] using result

end ContinuousRectangleTilings
