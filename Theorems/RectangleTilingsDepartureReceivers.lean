import Theorems.RectangleTilingsWholeFingerOutletPlacement
import Theorems.RectangleTilingsWholeFingerRemainderGeometry

/-! Actual departure faces receive the unchanged native packet fragments. -/

set_option autoImplicit false
set_option maxHeartbeats 3500000
noncomputable section

namespace ContinuousRectangleTilings

open SparseDetours TerminalEscapes

theorem PrivateWrapper.departure_interval_fits (start level : ℤ) (height length gap receivingHeight : ℕ)
    (hHeight : 0 < height) (hReceiving : receivingHeight ≤ gap)
    (hCommon : level + (length : ℤ) + gap ≤ start ∨ start + (height : ℤ) + gap ≤ level) :
    let dep := PrivateWrapper.departure start height level length
    let low := PrivateWrapper.columnStart (fun _ : Unit => dep) level ()
    let high := low + PrivateWrapper.columnHeight (fun _ : Unit => dep) (fun _ => 0) level length ()
    let before := decide (level + (length : ℤ) ≤ start)
    low ≤ (if before then start - (receivingHeight : ℤ) else start + height) ∧
      (if before then start else start + height + (receivingHeight : ℤ)) ≤ high ∧
      (if before then high else low) = dep ∧
      (if before then start else start + (height : ℤ)) = dep := by
  dsimp only
  have hh : (0 : ℤ) < height := Int.natCast_pos.mpr hHeight
  have hr := Int.ofNat_le.mpr hReceiving
  simp only [PrivateWrapper.columnHeight_cast, PrivateWrapper.columnStart, PrivateWrapper.columnFinish,
    Nat.cast_zero, add_zero]
  by_cases hb : level + (length : ℤ) ≤ start
  · have hc : level + (length : ℤ) + gap ≤ start := by rcases hCommon with hc | hc <;> omega
    simp only [PrivateWrapper.departure, if_pos hb, decide_eq_true hb, if_true,
      min_eq_right (by omega : level ≤ start), max_eq_left hb]
    exact ⟨by omega, by omega, by omega, True.intro⟩
  · have hc : start + (height : ℤ) + gap ≤ level := by rcases hCommon with hc | hc <;> omega
    have hs : start + (height : ℤ) ≤ level := by omega
    have he : start + (height : ℤ) ≤ level + (length : ℤ) := by omega
    simp only [PrivateWrapper.departure, if_neg hb, decide_eq_false hb, Bool.false_eq_true, if_false,
      min_eq_left hs, max_eq_right he]
    exact ⟨le_rfl, by omega, True.intro, True.intro⟩

def nativeDepartureColumn {κ : Type} (mesh : ℕ) (room : κ → HalfOpenLatticeBox 3)
    (q : κ → Site 2) (level : ℤ) (length : ℕ) (i : κ) : HalfOpenLatticeBox 3 :=
  tailPrismBox (PrivateWrapper.columnStart (fun k => PrivateWrapper.departure (nativeRoomStart room k)
      (nativeRoomHeight room k) level length) level i)
    (PrivateWrapper.columnHeight (fun k => PrivateWrapper.departure (nativeRoomStart room k)
      (nativeRoomHeight room k) level length) (fun _ => 0) level length i) (square mesh (q i))

section Selected

variable {κ ι : Type} [Fintype κ]
  {mesh : ℕ+} {bound capDepth normalPeriod : ℕ} {ambient : HalfOpenLatticeBox 3}
  {physical room : κ → HalfOpenLatticeBox 3} {lo hi phase : ℤ}
  (G : RawWholeFingerGeometry mesh bound capDepth ambient physical room lo hi phase normalPeriod)
  {J : Finset ι} {R : ι → HalfOpenLatticeBox 3} {normal : ι → Fin 3} {own : κ → ι}
  {N rodCount gap margin length : ℕ} {q : κ → Site 2} {y : κ → ℤ} {level spineY : ℤ}
  (S : PrivateWrapper.SelectedPlacement J (nativeRoomBase room) R normal own
    (nativeRoomStart room) (nativeRoomHeight room) (RodPrivateColumns.transverse ambient) lo hi phase
    N rodCount mesh (wholeFingerWidth bound mesh capDepth) mesh gap margin length q y level spineY)

include G S

theorem RawWholeFingerGeometry.outlet_normal_fits_departureColumn
    {P : Finset (Box 3)} {M a K packetGap : ℕ} (i : κ)
    (X : ExteriorReceiver P M a K packetGap (wholeNativeEnclosure mesh room q y i))
    (hAxis : X.axis = 0)
    (hReflected : X.reflected = decide (level + (length : ℤ) ≤ nativeRoomStart room i))
    (hHeight : X.height ≤ gap) :
    let C := nativeDepartureColumn mesh room q level length i
    C.lower 0 ≤ X.receivingBox.lower 0 ∧ X.receivingBox.upper 0 ≤ C.upper 0 ∧
      (if X.reflected then C.upper 0 = (room i).lower 0 else C.lower 0 = (room i).upper 0) ∧
      (if X.reflected then X.receivingBox.upper 0 = C.upper 0 else X.receivingBox.lower 0 = C.lower 0) := by
  intro C
  have hH : 0 < nativeRoomHeight room i := by
    have hh := G.fat i 0
    have hp : (0 : ℤ) < mesh := Int.natCast_pos.mpr mesh.pos
    rw [← G.source_height_cast i] at hh
    exact Int.natCast_pos.mp (by omega)
  have hScalar := PrivateWrapper.departure_interval_fits (nativeRoomStart room i) level
    (nativeRoomHeight room i) length gap X.height hH hHeight (S.commonNative i)
  have hEnd : nativeRoomStart room i + (nativeRoomHeight room i : ℤ) = (room i).upper 0 := by
    rw [G.source_height_cast]
    dsimp [nativeRoomStart]
    omega
  have hStart : nativeRoomStart room i = (room i).lower 0 := rfl
  have hLow : C.lower 0 = PrivateWrapper.columnStart
      (fun _ : Unit => PrivateWrapper.departure (nativeRoomStart room i) (nativeRoomHeight room i) level length) level () := rfl
  have hHigh : C.upper 0 = PrivateWrapper.columnStart
      (fun _ : Unit => PrivateWrapper.departure (nativeRoomStart room i) (nativeRoomHeight room i) level length) level () +
      PrivateWrapper.columnHeight (fun _ : Unit => PrivateWrapper.departure (nativeRoomStart room i)
        (nativeRoomHeight room i) level length) (fun _ => 0) level length () := rfl
  have hRL : X.receivingBox.lower 0 = if X.reflected then nativeRoomStart room i - (X.height : ℤ)
      else nativeRoomStart room i + (nativeRoomHeight room i : ℤ) := by
    simp [ExteriorReceiver.receivingBox, hAxis, wholeNativeEnclosure, HalfOpenLatticeBox.farLayerBox,
      HalfOpenLatticeBox.axisSlab, tailPrismBox]
  have hRU : X.receivingBox.upper 0 = if X.reflected then nativeRoomStart room i
      else nativeRoomStart room i + (nativeRoomHeight room i : ℤ) + (X.height : ℤ) := by
    simp [ExteriorReceiver.receivingBox, hAxis, wholeNativeEnclosure, HalfOpenLatticeBox.farLayerBox,
      HalfOpenLatticeBox.axisSlab, tailPrismBox]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hLow, hRL, hReflected]
    exact hScalar.1
  · rw [hHigh, hRU, hReflected]
    exact hScalar.2.1
  · rw [hLow, hHigh]
    have he := hScalar.2.2.1.trans hScalar.2.2.2.symm
    rw [← hReflected] at he
    cases hb : X.reflected <;> simp only [hb, Bool.false_eq_true, if_false, if_true] at he ⊢
    · exact he.trans hEnd
    · exact he.trans hStart
  · rw [hRL, hRU, hLow, hHigh]
    have he := hScalar.2.2.1.trans hScalar.2.2.2.symm
    rw [← hReflected] at he
    cases hb : X.reflected <;> simp only [hb, Bool.false_eq_true, if_false, if_true] at he ⊢ <;> exact he.symm

end Selected

end ContinuousRectangleTilings
