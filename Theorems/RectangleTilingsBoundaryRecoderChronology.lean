import Theorems.RectangleTilingsActualCollectorSlotJoin

/-! A boundary-retaining recoder leaves two full periodic pads around
the complete list of internal normal/residue slots. -/

set_option autoImplicit false
set_option maxHeartbeats 3300000

namespace ContinuousRectangleTilings

structure BoundaryRecoderChronology (M : ℕ+) (W : EventInterval)
    (pad terminalMax slotWidth : ℕ) where
  rear : ℕ
  rear_ge : pad ≤ rear
  pad_periodic : (M : ℕ) ∣ pad
  rear_periodic : (M : ℕ) ∣ rear
  slot_periodic : (M : ℕ) ∣ slotWidth
  room : pad + (3 * (M : ℕ)) * slotWidth + rear = W.width
  core : LiteralMovieChronology (W.lower + (pad : ℤ)) (W.upper - (rear : ℤ)) M
  count : core.count = 3 * (M : ℕ)
  slots : ∀ r : CollectorPhaseGroup M, let k := (collectorPhaseIndex M r).val
    (core.cell k).lower = W.lower + ((pad + k * slotWidth : ℕ) : ℤ) ∧
    (core.cell k).upper = W.upper - ((rear + ((3 * (M : ℕ)) - (k + 1)) * slotWidth : ℕ) : ℤ) ∧
    (core.cell k).width = slotWidth
  terminal_fits_pad : terminalMax ≤ pad
  terminal_fits_slot : terminalMax ≤ slotWidth

theorem exists_uniform_boundaryRecoderChronology (M : ℕ+) (endMinimum terminalMax phaseMinimum : ℕ) :
    ∃ pad slotWidth required : ℕ,
      0 < pad ∧ endMinimum ≤ pad ∧ terminalMax ≤ pad ∧
      0 < slotWidth ∧ phaseMinimum ≤ slotWidth ∧ (M : ℕ) ∣ required ∧
      ∀ W : EventInterval, required ≤ W.width → (M : ℕ) ∣ W.width →
        Nonempty (BoundaryRecoderChronology M W pad terminalMax slotWidth) := by
  obtain ⟨slotWidth, hPhase, hPosS, hSPer, build⟩ := exists_collectorPhaseChronology M (max terminalMax phaseMinimum)
  let pad := (max endMinimum terminalMax + 1) * (M : ℕ)
  let coreWidth := (3 * (M : ℕ)) * slotWidth
  let required := pad + coreWidth + pad
  have hPad := Nat.le_mul_of_pos_right (max endMinimum terminalMax + 1) M.pos
  have hPos : 0 < pad := (Nat.zero_lt_succ _).trans_le hPad
  have hEnds : endMinimum ≤ pad := (le_max_left _ _).trans ((Nat.le_succ _).trans hPad)
  have hTerm : terminalMax ≤ pad := (le_max_right _ _).trans ((Nat.le_succ _).trans hPad)
  have hPadPer : (M : ℕ) ∣ pad := dvd_mul_left _ _
  have hCPer : (M : ℕ) ∣ coreWidth := hSPer.trans (dvd_mul_left _ _)
  refine ⟨pad, slotWidth, required, hPos, hEnds, hTerm, hPosS, (le_max_right _ _).trans hPhase,
    dvd_add (dvd_add hPadPer hCPer) hPadPer, ?_⟩
  intro W hW hWPer
  let rear := W.width - (pad + coreWidth)
  have hSplit : pad + coreWidth + rear = W.width := by dsimp only [rear, required] at *; omega
  have hRear : pad ≤ rear := by dsimp only [rear, required] at *; omega
  have hRearPer : (M : ℕ) ∣ rear := Nat.dvd_sub hWPer (dvd_add hPadPer hCPer)
  let s := W.lower + (pad : ℤ)
  have hEnd : s + (coreWidth : ℤ) = W.upper - (rear : ℤ) := by
    have h := congrArg (fun n : ℕ => (n : ℤ)) hSplit
    change ((pad + coreWidth + rear : ℕ) : ℤ) = (W.width : ℤ) at h
    rw [W.width_cast] at h
    push_cast at h
    dsimp only [s]
    omega
  obtain ⟨C, _, _, hCount, hSlots, _⟩ := build s coreWidth hCPer le_rfl
  have hc : C.count = 3 * (M : ℕ) := hCount.mpr rfl
  have hData :
      ∃ T : LiteralMovieChronology s (s + (coreWidth : ℤ)) M,
        T.count = 3 * (M : ℕ) ∧
        ∀ r : CollectorPhaseGroup M, let k := (collectorPhaseIndex M r).val
          (T.cell k).lower = W.lower + ((pad + k * slotWidth : ℕ) : ℤ) ∧
          (T.cell k).upper = W.upper - ((rear + ((3 * (M : ℕ)) - (k + 1)) * slotWidth : ℕ) : ℤ) ∧
          (T.cell k).width = slotWidth := by
    refine ⟨C, hc, ?_⟩
    intro r k
    obtain ⟨hk, hLo, hHi, hWidth⟩ := hSlots r
    have hk' : k + 1 ≤ 3 * (M : ℕ) := by have h := (collectorPhaseIndex M r).isLt; omega
    have hCut : (k + 1) * slotWidth + ((3 * (M : ℕ)) - (k + 1)) * slotWidth = coreWidth := by
      rw [← Nat.add_mul, Nat.add_sub_of_le hk']
    have hCutZ := congrArg (fun n : ℕ => (n : ℤ)) hCut
    change ((((k + 1) * slotWidth + ((3 * (M : ℕ)) - (k + 1)) * slotWidth : ℕ)) : ℤ) =
      (coreWidth : ℤ) at hCutZ
    rw [Nat.cast_add] at hCutZ
    refine ⟨?_, ?_, hWidth⟩
    · rw [hLo, Nat.cast_add]
      ring
    · calc
        (C.cell k).upper = s + ((((k + 1) * slotWidth : ℕ)) : ℤ) := hHi
        _ = (s + (coreWidth : ℤ)) - ((((3 * (M : ℕ)) - (k + 1)) * slotWidth : ℕ) : ℤ) := by
          linarith only [hCutZ]
        _ = _ := by rw [hEnd, Nat.cast_add]; ring
  rw [hEnd] at hData
  obtain ⟨T, hCountT, hST⟩ := hData
  exact ⟨⟨rear, hRear, hPadPer, hRearPer, hSPer, hSplit, T, hCountT, hST, hTerm, (le_max_left _ _).trans hPhase⟩⟩

namespace BoundaryRecoderChronology

variable {M : ℕ+} {W : EventInterval} {pad terminalMax slotWidth : ℕ}
    (D : BoundaryRecoderChronology M W pad terminalMax slotWidth)

def targetOffset (forward : Bool) (r : CollectorPhaseGroup M) : ℕ :=
  let k := (collectorPhaseIndex M r).val
  if forward then pad + k * slotWidth else D.rear + ((3 * (M : ℕ)) - (k + 1)) * slotWidth

theorem targetOffset_spec (forward : Bool) (r : CollectorPhaseGroup M) :
    let k := (collectorPhaseIndex M r).val
    let depth := D.targetOffset forward r
    pad ≤ depth ∧ (M : ℕ) ∣ depth ∧ depth + terminalMax ≤ W.width ∧
    (if forward then (D.core.cell k).lower = W.lower + (depth : ℤ)
      else (D.core.cell k).upper = W.upper - (depth : ℤ)) := by
  intro k depth
  have hk := (collectorPhaseIndex M r).isLt
  have hl : k * slotWidth ≤ (3 * (M : ℕ)) * slotWidth :=
    Nat.mul_le_mul_right _ hk.le
  have hr : ((3 * (M : ℕ)) - (k + 1)) * slotWidth ≤ (3 * (M : ℕ)) * slotWidth :=
    Nat.mul_le_mul_right _ (Nat.sub_le _ _)
  dsimp only [k] at hl hr
  have hs := D.room
  have hRear := D.rear_ge
  have ht := D.terminal_fits_pad
  cases forward
  · simp only [depth, targetOffset, Bool.false_eq_true, if_false]
    exact ⟨by omega, dvd_add D.rear_periodic (D.slot_periodic.trans (dvd_mul_left _ _)), by omega, (D.slots r).2.1⟩
  · simp only [depth, targetOffset, if_true]
    exact ⟨by omega, dvd_add D.pad_periodic (D.slot_periodic.trans (dvd_mul_left _ _)), by omega, (D.slots r).1⟩

end BoundaryRecoderChronology
end ContinuousRectangleTilings

