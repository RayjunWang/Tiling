import Theorems.RectangleTilingsWholeFingerPositiveOutlets
import Theorems.RectangleTilingsProducerCollarInventory

/-! A late collar height does not force an early native escape gap.
Choose the direction of its actual outlet after that height is known. -/

set_option autoImplicit false
set_option maxHeartbeats 850000
noncomputable section

namespace ContinuousRectangleTilings

def inwardProducerOrientation (upper finish : ℤ) (height : ℕ) : Bool :=
  decide (upper < finish + (height : ℤ))

theorem inwardProducerOrientation_range (lower upper start finish : ℤ) (height bound : ℕ)
    (hLower : lower < finish) (hUpper : start < upper)
    (hBound : finish - start ≤ (bound : ℤ))
    (hRoom : (bound : ℤ) + 2 * (height : ℤ) ≤ upper - lower) :
    let reflected := inwardProducerOrientation upper finish height
    lower ≤ (if reflected then start - height else finish) ∧
      (if reflected then start - height else finish) + (height : ℤ) ≤ upper := by
  classical
  dsimp only [inwardProducerOrientation]
  by_cases hh : upper < finish + (height : ℤ)
  · simp only [hh, decide_true, if_true]
    constructor <;> omega
  · simp only [hh, decide_false, Bool.false_eq_true, if_false]
    constructor <;> omega

theorem RawWholeFingerGeometry.native_outlet_orientation_range {κ : Type}
    {mesh : ℕ+} {bound capDepth normalPeriod : ℕ} {ambient : HalfOpenLatticeBox 3}
    {physical room : κ → HalfOpenLatticeBox 3} {lo hi phase : ℤ}
    (G : RawWholeFingerGeometry mesh bound capDepth ambient physical room lo hi phase normalPeriod)
    (height : ℕ)
    (hRoom : (wholeFingerWidth bound mesh capDepth : ℤ) + 2 * (height : ℤ) ≤ hi - lo) :
    ∀ i,
      let reflected := inwardProducerOrientation hi ((room i).upper 0) height
      lo ≤ (if reflected then (room i).lower 0 - height else (room i).upper 0) ∧
        (if reflected then (room i).lower 0 - height else (room i).upper 0) + (height : ℤ) ≤ hi := by
  intro i
  have hInner := G.innerDepth i
  have hWidth := G.width i 0
  have hm : (0 : ℤ) < mesh := Int.natCast_pos.mpr mesh.pos
  have hMin := min_le_left hi ((room i).upper 0)
  have hMax := le_max_right lo ((room i).lower 0)
  apply inwardProducerOrientation_range lo hi ((room i).lower 0) ((room i).upper 0) height
    (wholeFingerWidth bound mesh capDepth)
  · omega
  · omega
  · exact hWidth
  · exact hRoom

theorem ExteriorReceiver.sourceCollarStart_of_native_orientation {κ : Type}
    {P : Finset (Box 3)} {M a K gap mesh : ℕ} {room : κ → HalfOpenLatticeBox 3}
    {q : κ → Site 2} {y : κ → ℤ} (i : κ) (height : ℕ) (lo hi : ℤ)
    (hHeight : (nativeRoomHeight room i : ℤ) = (room i).upper 0 - (room i).lower 0)
    (hRange : lo ≤ (if inwardProducerOrientation hi ((room i).upper 0) height then
        (room i).lower 0 - height else (room i).upper 0) ∧
      (if inwardProducerOrientation hi ((room i).upper 0) height then
        (room i).lower 0 - height else (room i).upper 0) + (height : ℤ) ≤ hi)
    (X : ExteriorReceiver P M a K gap (wholeNativeEnclosure mesh room q y i))
    (hRef : X.reflected = inwardProducerOrientation hi ((room i).upper 0) height) :
    lo ≤ X.sourceCollarStart height ∧ X.sourceCollarStart height + (height : ℤ) ≤ hi := by
  simpa only [ExteriorReceiver.sourceCollarStart, hRef, wholeNativeEnclosure,
    tailPrismBox, Fin.cons_zero, nativeRoomStart, hHeight, add_sub_cancel] using hRange

end ContinuousRectangleTilings
