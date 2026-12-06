import Theorems.RectangleTilingsInsetPhaseCapRecoding
import Theorems.RectangleTilingsFinitePhysicalWindowOutlet

/-! Preserve an actual early cap outlet while routing through a four-cell
relay. Only the final cell needs the late outgoing width and gap. -/

set_option autoImplicit false
set_option maxHeartbeats 5700000
noncomputable section

namespace ContinuousRectangleTilings

theorem TwoAxisCondition.exists_relayActualCapOutlet_three {P : Finset (Box 3)}
    (hP : TwoAxisCondition P) :
    ∃ D : ℕ, 0 < D ∧
    ∀ (M : ℕ+) (_hM : ∀ T ∈ P, ∀ j, (T j : ℕ) ∣ (M : ℕ)), D ≤ (M : ℕ) →
    ∃ minimum : ℕ, 0 < minimum ∧
    ∀ a : ℕ, minimum ≤ a → Nat.ModEq (M : ℕ) a 1 →
    ∀ oldK : ℕ, ∃ K fat clear : ℕ, 0 < fat ∧ 0 < clear ∧
    ∀ earlyGap lateGap lateHeight : ℕ,
      clear ≤ earlyGap → clear ≤ lateGap → a * (M : ℕ) + lateGap ≤ lateHeight →
    ∀ {cap : HalfOpenLatticeBox 3}
      (oldX : ExteriorReceiver P M a oldK earlyGap cap) (F : HalfOpenLatticeBox 2)
      (oldHeight buffer : ℕ) (upper : Bool),
      oldX.axis = 0 → oldX.reflected = upper → a * (M : ℕ) + earlyGap ≤ oldX.height →
      oldX.height ≤ oldHeight → clear ≤ buffer →
      (∀ j : Fin 2, F.lower j ≤ oldX.frame.frame.box.lower j.succ ∧
        oldX.frame.frame.box.upper j.succ ≤ F.upper j) →
    let receiver := tailPrismBox (oldX.sourceCollarStart oldHeight) oldHeight F
    let early := fixedReceiverBuffer receiver 0 upper buffer
    ∀ {U : Finset (Site 3)} (A : ExteriorFatChart fat U) (head tail : Fin A.count),
      A.count ≤ 4 → head ≠ tail → A.cell head = early → A.closedFace head 0 upper →
      Disjoint cap.finsetCells U →
      Disjoint cap.finsetCells ((A.cell tail).farLayerBox 0 upper lateHeight).finsetCells →
      Disjoint U ((A.cell tail).farLayerBox 0 upper lateHeight).finsetCells →
      ((a * (M : ℕ) + lateGap : ℕ) : ℤ) ≤ (A.cell tail).upper 0 - (A.cell tail).lower 0 →
      (∀ j ≠ (0 : Fin 3), (projectedOutletWindowWidth M a K lateGap : ℤ) ≤
        (A.cell tail).upper j - (A.cell tail).lower j) →
      FiniteRegionTiling P (cap.finsetCells ∪ oldX.output) →
      ∃ X : ExteriorReceiver P M a K lateGap (A.cell tail),
        X.source = A.cell tail ∧ X.axis = 0 ∧ X.reflected = upper ∧ X.height = lateHeight ∧
        (∀ j : Fin 2, (A.cell tail).lower j.succ ≤ X.frame.frame.box.lower j.succ ∧
          X.frame.frame.box.upper j.succ ≤ (A.cell tail).upper j.succ) ∧
        FiniteRegionTiling P ((cap.finsetCells ∪ U) ∪ X.output) ∧
        finiteRegionCharge P X.output = -finiteRegionCharge P (cap.finsetCells ∪ U) := by
  obtain ⟨D, hD, fill⟩ := hP.exists_positiveFinitePhysicalWindowOutlet_disjointFarLayer_three
  refine ⟨D, hD, ?_⟩
  intro M hM hD
  obtain ⟨minimum, hMin, fill⟩ := fill M hM hD
  refine ⟨minimum, hMin, ?_⟩
  intro a ha haM oldK
  obtain ⟨K, fat, clear, hFat, hClear, fill⟩ := fill a ha haM 4 oldK (2 * (a * M))
  refine ⟨K, fat, clear, hFat, hClear, ?_⟩
  intro earlyGap lateGap lateHeight hEarly hLate hLateHeight cap oldX F oldHeight buffer upper
    hAxis hRef hDepth hH hBuffer hFrame receiver early U A head tail
    hCount hDistinct hHead hClosed hCapBody hCapFar hBodyFar hDepthTail hWidth hCap
  let host := A.cell tail
  obtain ⟨H, hLiteral, hNest, hWidths, hLower, hUpper, hLateral, hApart⟩ :=
    oldX.exists_sourceCollarInventory (hMin.trans_le ha) hAxis hDepth oldHeight earlyGap hH le_rfl F hFrame
  have hBoundary (p : Fin oldX.packet.count) (j : Fin 3) :
      ((H p).lower j = receiver.lower j ∨ (earlyGap : ℤ) ≤ (H p).lower j - receiver.lower j) ∧
      ((H p).upper j = receiver.upper j ∨ (earlyGap : ℤ) ≤ receiver.upper j - (H p).upper j) := by
    refine Fin.cases ?_ (fun k => ?_) j
    · exact ⟨hLower p, hUpper p⟩
    · exact ⟨Or.inr (hLateral p k).1, Or.inr (hLateral p k).2⟩
  have hWide (p : Fin oldX.packet.count) (j : Fin 3) :
      (minimum : ℤ) ≤ (H p).upper j - (H p).lower j ∧
        (H p).upper j - (H p).lower j ≤ ((2 * (a * M) : ℕ) : ℤ) :=
    ⟨(Int.ofNat_le.mpr ha).trans (hWidths p j).1, (hWidths p j).2⟩
  have hBuffered (p : Fin oldX.packet.count) :=
    fixedReceiverBuffer_oldClear receiver (H p) 0 upper buffer earlyGap clear
      hBuffer hEarly (hNest p) (hBoundary p)
  have hNestHead (p : Fin oldX.packet.count) : (H p).IsNestedIn (A.cell head) := hHead.symm ▸ (hBuffered p).1
  have hLocal (p : Fin oldX.packet.count) : A.HoleClear clear head (H p) := by
    intro j
    rw [hHead]
    by_cases hj : j = 0
    · subst j
      obtain ⟨hl, hu⟩ := (hBuffered p).2 0
      refine ⟨hl.imp_left ?_, hu.imp_left ?_⟩
      · rintro ⟨he, h | h⟩
        · exact (h rfl).elim
        · exact ⟨he, h ▸ hClosed⟩
      · rintro ⟨he, h | h⟩
        · exact (h rfl).elim
        · exact ⟨he, h ▸ hClosed⟩
    · obtain ⟨k, rfl⟩ := Fin.exists_succ_eq.mpr hj
      obtain ⟨hl, hu⟩ := hLateral p k
      obtain ⟨heL, heU⟩ := (fixedReceiverBuffer_keeps_cap_face receiver 0 upper buffer).2 k.succ
        k.succ_ne_zero
      exact ⟨Or.inr (heL.symm ▸ (Int.ofNat_le.mpr hEarly).trans hl),
        Or.inr (heU.symm ▸ (Int.ofNat_le.mpr hEarly).trans hu)⟩
  have hSep : Pairwise fun p q => (H p).SeparatedBy (H q) (clear : ℤ) := by
    intro p q hn
    obtain ⟨j, h⟩ := hApart hn
    have hG : (clear : ℤ) ≤ earlyGap := Int.ofNat_le.mpr hEarly
    exact ⟨j, h.imp (fun hh => by omega) (fun hh => by omega)⟩
  have hSelf : (A.cell tail).IsNestedIn (A.cell tail) := fun j => ⟨le_rfl,
    sub_nonneg.mp ((Int.natCast_nonneg fat).trans (A.width tail j)), le_rfl⟩
  obtain ⟨X, hSource, hXaxis, hXref, hHX, hXframe, hTile, hCharge⟩ :=
    fill lateGap lateHeight hLate hLateHeight host A head tail oldX.packet.count H (A.cell tail) 0 upper
      hDistinct oldX.packet.count_le hCount hBodyFar hNestHead hWide hLocal hSep hSelf hSelf
      (by cases upper <;> rfl) hDepthTail
      (fun j hj => by simpa only [projectedOutletWindowWidth, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] using hWidth j hj)
  rw [hLiteral] at hTile hCharge
  have hOldInside : oldX.output ⊆ U := by
    rw [← hLiteral]
    intro u hu
    obtain ⟨p, _, hu⟩ := Finset.mem_biUnion.mp hu
    exact A.cell_subset head ((hNestHead p).finsetCells_subset hu)
  have hXfar : X.output ⊆ (host.farLayerBox 0 upper lateHeight).finsetCells := by
    have ht := X.output_subset_receivingBox
    simpa only [ExteriorReceiver.receivingBox, hXaxis, hXref, hHX] using ht
  have hXCap := hCapFar.mono_right hXfar
  have hXBody := hBodyFar.mono_right hXfar
  have hWhole := FiniteRegionTiling.join_receiver_recoding cap.finsetCells U oldX.output X.output
    hOldInside hCapBody hXCap hXBody hCap hTile
  refine ⟨X, hSource, hXaxis, hXref, hHX, fun j => hXframe j.succ j.succ_ne_zero, hWhole, ?_⟩
  have hAll := hWhole.charge_eq_zero
  rw [finiteRegionCharge_union _ _ _ (Finset.disjoint_union_left.mpr ⟨hXCap, hXBody⟩)] at hAll
  exact eq_neg_of_add_eq_zero_right hAll

end ContinuousRectangleTilings
