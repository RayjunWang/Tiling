import Theorems.RectangleTilingsWholeFingerPositiveOutlets
import Theorems.RectangleTilingsPrivateRemainderChart
import Theorems.RectangleTilingsPacketFrameSeparation

/-! Native outlets enter their own actual departure columns. -/

set_option autoImplicit false
set_option maxHeartbeats 3500000
noncomputable section

namespace ContinuousRectangleTilings

open SparseDetours TerminalEscapes

theorem RawWholeFingerGeometry.outlet_subset_departureColumn {κ ι : Type} [Fintype κ]
    {mesh : ℕ+} {bound capDepth normalPeriod : ℕ} {ambient : HalfOpenLatticeBox 3}
    {physical room : κ → HalfOpenLatticeBox 3} {lo hi phase : ℤ}
    (G : RawWholeFingerGeometry mesh bound capDepth ambient physical room lo hi phase normalPeriod)
    {J : Finset ι} {R : ι → HalfOpenLatticeBox 3} {normal : ι → Fin 3} {own : κ → ι}
    {N rodCount gap margin length : ℕ} {q : κ → Site 2} {y : κ → ℤ} {level spineY : ℤ}
    (S : PrivateWrapper.SelectedPlacement J (nativeRoomBase room) R normal own
      (nativeRoomStart room) (nativeRoomHeight room) (RodPrivateColumns.transverse ambient) lo hi phase
      N rodCount mesh (wholeFingerWidth bound mesh capDepth) mesh gap margin length q y level spineY)
    {P : Finset (Box 3)} {M a K packetGap : ℕ} (i : κ)
    (X : ExteriorReceiver P M a K packetGap (wholeNativeEnclosure mesh room q y i))
    (hAxis : X.axis = 0)
    (hReflected : X.reflected = decide (level + (length : ℤ) ≤ nativeRoomStart room i))
    (hHeight : X.height ≤ gap)
    (hFrame : ∀ j : Fin 2, q i j ≤ X.frame.frame.box.lower j.succ ∧
      X.frame.frame.box.upper j.succ ≤ q i j + (mesh : ℤ)) :
    X.output ⊆ (tailPrismBox
      (PrivateWrapper.columnStart (fun k => PrivateWrapper.departure (nativeRoomStart room k)
        (nativeRoomHeight room k) level length) level i)
      (PrivateWrapper.columnHeight (fun k => PrivateWrapper.departure (nativeRoomStart room k)
        (nativeRoomHeight room k) level length) (fun _ => 0) level length i)
      (square mesh (q i))).finsetCells := by
  intro u hu
  have hLayer := ((X.receivingBox).mem_finsetCells_iff u).mp (X.output_subset_receivingBox hu) 0
  have hActualFrame := (X.frame.frame.box.mem_finsetCells_iff u).mp (X.output_subset_frame hu)
  have hWidth := G.fat i 0
  have hStart : nativeRoomStart room i = (room i).lower 0 := rfl
  have hNormalHeight := G.source_height_cast i
  have hm : (0 : ℤ) < mesh := Int.natCast_pos.mpr mesh.pos
  have hPacketHeight := Int.ofNat_le.mpr hHeight
  have hLen : (0 : ℤ) ≤ length := Int.natCast_nonneg _
  rw [← tailPrismCells_box]
  apply (mem_tailPrismCells _ _ _ u).mpr
  have hLateral : (fun j => u j.succ) ∈ (square mesh (q i)).finsetCells := by
    apply ((square mesh (q i)).mem_finsetCells_iff _).mpr
    intro j
    have hh := hActualFrame j.succ
    have hf := hFrame j
    change q i j ≤ u j.succ ∧ u j.succ < q i j + (mesh : ℤ)
    exact ⟨hf.1.trans hh.1, hh.2.trans_le hf.2⟩
  by_cases hb : level + (length : ℤ) ≤ nativeRoomStart room i
  · have hRef : X.reflected = true := hReflected.trans (decide_eq_true hb)
    have hBefore : level + (length : ℤ) + gap ≤ nativeRoomStart room i := by
      rcases S.commonNative i with hh | hh
      · exact hh
      · dsimp [nativeRoomStart] at hb ⊢
        omega
    simp only [ExteriorReceiver.receivingBox, hAxis, hRef, wholeNativeEnclosure,
      HalfOpenLatticeBox.farLayerBox, HalfOpenLatticeBox.axisSlab, Function.update_self,
      tailPrismBox, Fin.cons_zero, if_true, Bool.true_eq_false, if_false] at hLayer
    rw [PrivateWrapper.columnHeight_cast]
    simp only [PrivateWrapper.columnStart, PrivateWrapper.columnFinish, PrivateWrapper.departure,
      if_pos hb, Nat.cast_zero, add_zero]
    have hs : level ≤ nativeRoomStart room i := by omega
    rw [min_eq_right hs, max_eq_left hb]
    exact ⟨by omega, by omega, hLateral⟩
  · have hRef : X.reflected = false := hReflected.trans (decide_eq_false hb)
    have hAfter : nativeRoomStart room i + (nativeRoomHeight room i : ℤ) + gap ≤ level := by
      rcases S.commonNative i with hh | hh
      · exact (hb (by omega)).elim
      · exact hh
    simp only [ExteriorReceiver.receivingBox, hAxis, hRef, wholeNativeEnclosure,
      HalfOpenLatticeBox.farLayerBox, HalfOpenLatticeBox.axisSlab, Function.update_self,
      tailPrismBox, Fin.cons_zero, Bool.false_eq_true, if_false] at hLayer
    rw [PrivateWrapper.columnHeight_cast]
    simp only [PrivateWrapper.columnStart, PrivateWrapper.columnFinish, PrivateWrapper.departure,
      if_neg hb, Nat.cast_zero, add_zero]
    have hs : nativeRoomStart room i + (nativeRoomHeight room i : ℤ) ≤ level := by omega
    have he : nativeRoomStart room i + (nativeRoomHeight room i : ℤ) ≤ level + (length : ℤ) := by omega
    rw [min_eq_left hs, max_eq_right he]
    exact ⟨by omega, by omega, hLateral⟩

end ContinuousRectangleTilings
