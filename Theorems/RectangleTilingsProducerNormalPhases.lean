import Theorems.RectangleTilingsNativeProducerOrientation
import Theorems.RectangleTilingsWholeFingerMiddleCharge

/-! Actual producer faces determine the normal phase of their one-sided
collars. The native direction is chosen after the late collar height. -/

set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section

namespace ContinuousRectangleTilings

theorem RawWholeFingerGeometry.native_outlet_orientation_phase {κ : Type}
    {mesh : ℕ+} {bound capDepth normalPeriod : ℕ} {ambient : HalfOpenLatticeBox 3}
    {physical room : κ → HalfOpenLatticeBox 3} {lo hi phase : ℤ}
    (G : RawWholeFingerGeometry mesh bound capDepth ambient physical room lo hi phase normalPeriod)
    (height : ℕ)
    (hRoom : (wholeFingerWidth bound mesh capDepth : ℤ) + 2 * (height : ℤ) ≤ hi - lo) (i : κ) :
    (if inwardProducerOrientation hi ((room i).upper 0) height
      then (room i).lower 0 else (room i).upper 0) ≡ phase [ZMOD (normalPeriod : ℤ)] := by
  have hRange := G.native_outlet_orientation_range height hRoom i
  have hh : (0 : ℤ) ≤ height := Int.natCast_nonneg _
  cases hr : inwardProducerOrientation hi ((room i).upper 0) height
  · simp only [hr, Bool.false_eq_true, if_false] at hRange ⊢
    have hUpper : (room i).upper 0 ≤ hi := by omega
    simpa only [min_eq_right hUpper] using G.innerUpper i
  · simp only [hr, if_true] at hRange ⊢
    have hLower : lo ≤ (room i).lower 0 := by omega
    simpa only [max_eq_right hLower] using G.innerLower i

theorem RawWholeFingerGeometry.enlarged_native_sourceCollar_phases {κ : Type}
    {P : Finset (Box 3)} {M a K gap : ℕ}
    {mesh : ℕ+} {bound capDepth normalPeriod : ℕ} {ambient : HalfOpenLatticeBox 3}
    {physical room : κ → HalfOpenLatticeBox 3} {lo hi phase : ℤ}
    (G : RawWholeFingerGeometry mesh bound capDepth ambient physical room lo hi phase normalPeriod)
    (height : ℕ) (hHeight : normalPeriod ∣ height)
    (hRoom : (wholeFingerWidth bound mesh capDepth : ℤ) + 2 * (height : ℤ) ≤ hi - lo)
    (E : κ → HalfOpenLatticeBox 2) (i : κ)
    (X : ExteriorReceiver P M a K gap
      (tailPrismBox (nativeRoomStart room i) (nativeRoomHeight room i) (E i)))
    (hRef : X.reflected = inwardProducerOrientation hi ((room i).upper 0) height) :
    X.sourceCollarStart height ≡ phase [ZMOD (normalPeriod : ℤ)] ∧
      X.sourceCollarStart height + (height : ℤ) ≡ phase [ZMOD (normalPeriod : ℤ)] := by
  apply X.sourceCollar_normal_phases height normalPeriod phase hHeight
  have h := G.native_outlet_orientation_phase height hRoom i
  simpa only [hRef, tailPrismBox, Fin.cons_zero, nativeRoomStart, G.source_height_cast, add_sub_cancel] using h

end ContinuousRectangleTilings
