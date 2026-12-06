import Theorems.RectangleTilingsBoundaryRecoderChronology

/-! Explicit late budgets for grouped native rooms. The previously fixed
input gap and widths are retained; only coarse rooms, source-group guards
and the real phase duration grow after the global count. -/

set_option autoImplicit false
set_option maxHeartbeats 3300000

namespace ContinuousRectangleTilings

structure GroupedPhaseBudget (M : ℕ+) (a K oldFat oldClear fat clear oldBound frameBound : ℕ) where
  packetGap : ℕ
  packetHeight : ℕ
  C : ℕ
  mesh : ℕ+
  packet_oldGap : oldClear ≤ packetGap
  packet_bulkGap : clear ≤ packetGap
  packet_depth : a * M + packetGap ≤ packetHeight
  packet_fits : packetHeight ≤ C
  coarse : 27 * fat < C
  old_fat : oldFat ≤ mesh
  packet_span : 2 * (a * M + packetGap) + 2 * packetGap + K * (a * M + M + packetGap) ≤ mesh
  old_fits : oldBound + oldClear ≤ mesh
  frame_fits : frameBound + 8 * C ≤ mesh
  mesh_periodic : (M : ℕ) ∣ (mesh : ℕ)

namespace GroupedPhaseBudget

variable {M : ℕ+} {a K oldFat oldClear fat clear oldBound frameBound : ℕ}

def lateralMinimum (B : GroupedPhaseBudget M a K oldFat oldClear fat clear oldBound frameBound) : ℕ :=
  5 * B.mesh + 8 * B.C

def phaseMinimum (B : GroupedPhaseBudget M a K oldFat oldClear fat clear oldBound frameBound) : ℕ :=
  2 * B.mesh + 6 * B.C + 1

def sameFaceGuard (B : GroupedPhaseBudget M a K oldFat oldClear fat clear oldBound frameBound) : ℕ :=
  6 * B.mesh + 6 * B.C + 1

def foreignGuard (B : GroupedPhaseBudget M a K oldFat oldClear fat clear oldBound frameBound) : ℕ :=
  3 * B.mesh + 6 * B.C + 1

def networkGuard (B : GroupedPhaseBudget M a K oldFat oldClear fat clear oldBound frameBound) : ℕ :=
  3 * B.mesh + 3 * B.C + 1

end GroupedPhaseBudget

theorem exists_groupedPhaseBudget (M : ℕ+) (a K oldFat oldClear fat clear oldBound frameBound : ℕ) :
    Nonempty (GroupedPhaseBudget M a K oldFat oldClear fat clear oldBound frameBound) := by
  let packetGap := oldClear + clear + 1
  let packetHeight := a * (M : ℕ) + packetGap
  let C := 27 * fat + packetHeight + 1
  let span := 2 * (a * (M : ℕ) + packetGap) + 2 * packetGap + K * (a * (M : ℕ) + M + packetGap)
  let size := oldFat + span + (oldBound + oldClear) + (frameBound + 8 * C) + 1
  let meshNat := (M : ℕ) * (size + 1)
  have hSize : size ≤ meshNat := (Nat.le_succ size).trans (Nat.le_mul_of_pos_left (size + 1) M.pos)
  let mesh : ℕ+ := ⟨meshNat, Nat.mul_pos M.pos (Nat.succ_pos _)⟩
  refine ⟨⟨packetGap, packetHeight, C, mesh, ?_, ?_, le_rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · dsimp [packetGap]
    omega
  · dsimp [packetGap]
    omega
  · dsimp [C]
    omega
  · dsimp [C]
    omega
  · change oldFat ≤ meshNat
    dsimp [size] at hSize
    omega
  · change span ≤ meshNat
    dsimp [size] at hSize
    omega
  · change oldBound + oldClear ≤ meshNat
    dsimp [size] at hSize
    omega
  · change frameBound + 8 * C ≤ meshNat
    dsimp [size] at hSize
    omega
  · exact dvd_mul_right (M : ℕ) (size + 1)

theorem exists_groupedBoundaryRecoderChronology
    (M : ℕ+) (a K oldFat oldClear fat clear oldBound frameBound endMinimum terminalMax : ℕ) :
    ∃ B : GroupedPhaseBudget M a K oldFat oldClear fat clear oldBound frameBound,
    ∃ pad slotWidth required : ℕ,
      0 < pad ∧ endMinimum ≤ pad ∧ terminalMax ≤ pad ∧ 0 < slotWidth ∧
      B.phaseMinimum ≤ slotWidth ∧ (M : ℕ) ∣ required ∧
      ∀ W : EventInterval, required ≤ W.width → (M : ℕ) ∣ W.width →
      ∃ D : BoundaryRecoderChronology M W pad terminalMax slotWidth,
        ∀ r : CollectorPhaseGroup M, B.phaseMinimum ≤ (D.core.cell (collectorPhaseIndex M r).val).width := by
  obtain ⟨B⟩ := exists_groupedPhaseBudget M a K oldFat oldClear fat clear oldBound frameBound
  obtain ⟨pad, slotWidth, required, hPad, hEnd, hTerm, hSlot, hPhase, hPer, build⟩ :=
    exists_uniform_boundaryRecoderChronology M endMinimum terminalMax B.phaseMinimum
  refine ⟨B, pad, slotWidth, required, hPad, hEnd, hTerm, hSlot, hPhase, hPer, ?_⟩
  intro W hW hWPer
  obtain ⟨D⟩ := build W hW hWPer
  refine ⟨D, fun r => ?_⟩
  rw [(D.slots r).2.2]
  exact hPhase

end ContinuousRectangleTilings
