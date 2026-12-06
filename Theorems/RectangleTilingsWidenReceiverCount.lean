import Theorems.RectangleTilingsCentralReceiverExterior

/-! Combine packet families chosen with different uniform count bounds. -/
set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings.ExteriorReceiver

variable {P : Finset (Box 3)} {M a K L gap : ℕ} {R : HalfOpenLatticeBox 3}

/-- Enlarging the inventory bound retains the literal source, frame, and boxes. -/
def widenCount (X : ExteriorReceiver P M a K gap R) (h : K ≤ L) : ExteriorReceiver P M a L gap R where
  source := X.source
  axis := X.axis
  reflected := X.reflected
  height := X.height
  height_pos := X.height_pos
  frame := X.frame
  charge := X.charge
  packet := { X.packet with count_le := X.packet.count_le.trans h }
  frame_axis := X.frame_axis
  frame_level := X.frame_level

@[simp] theorem output_widenCount (X : ExteriorReceiver P M a K gap R) (h : K ≤ L) :
    (X.widenCount h).output = X.output := rfl

end ContinuousRectangleTilings.ExteriorReceiver
