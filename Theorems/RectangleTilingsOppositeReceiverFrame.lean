import Theorems.RectangleTilingsNativeTrackReserve

/-! An actual outgoing frame on the opposite face of a charge receiver. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section

namespace ContinuousRectangleTilings

def HalfOpenLatticeBox.farLayerBox (B : HalfOpenLatticeBox 3) (i : Fin 3)
    (reverse : Bool) (height : ℕ) : HalfOpenLatticeBox 3 :=
  B.axisSlab i (if reverse then B.lower i - (height : ℤ) else B.upper i)
    (if reverse then B.lower i else B.upper i + (height : ℤ))

@[simp] theorem HalfOpenLatticeBox.farLayerBox_normal_lower (B : HalfOpenLatticeBox 3)
    (i : Fin 3) (reverse : Bool) (height : ℕ) :
    (B.farLayerBox i reverse height).lower i =
      if reverse then B.lower i - (height : ℤ) else B.upper i := by
  simp [HalfOpenLatticeBox.farLayerBox, HalfOpenLatticeBox.axisSlab]

@[simp] theorem HalfOpenLatticeBox.farLayerBox_normal_upper (B : HalfOpenLatticeBox 3)
    (i : Fin 3) (reverse : Bool) (height : ℕ) :
    (B.farLayerBox i reverse height).upper i =
      if reverse then B.lower i else B.upper i + (height : ℤ) := by
  simp [HalfOpenLatticeBox.farLayerBox, HalfOpenLatticeBox.axisSlab]

private def oppositeReceiverFrameBox (B : HalfOpenLatticeBox 3) (i : Fin 3) (reverse : Bool)
    (D : ℕ) : HalfOpenLatticeBox 3 :=
  let level := if reverse then B.lower i else B.upper i
  ⟨fun j => if j = i then level - (D : ℤ) else B.lower j + (D : ℤ),
    fun j => if j = i then level + (D : ℤ) else B.upper j - (D : ℤ)⟩

/-- A literal regular receiver and its far layer have a shared frame
whose full tangential length is determined by the receiver itself. -/
theorem HalfOpenLatticeBox.exists_farLayerOutgoingFrame
    (B : HalfOpenLatticeBox 3) (i : Fin 3) (reverse : Bool) (height D : ℕ)
    (hDepth : (D : ℤ) ≤ B.upper i - B.lower i) (hH : D ≤ height) :
    let C := B.farLayerBox i reverse height
    ∃ W : OrientedFatFaceFrame (fun b : Bool => if b then C else B) D false true,
      W.frame.axis = i ∧ W.frame.level = (if reverse then B.lower i else B.upper i) ∧
      ∀ j ≠ i, W.frame.box.upper j - W.frame.box.lower j = B.upper j - B.lower j - 2 * (D : ℤ) := by
  intro C
  let cell : Bool → HalfOpenLatticeBox 3 := fun b => if b then C else B
  let box := oppositeReceiverFrameBox B i reverse D
  have hH' : (D : ℤ) ≤ height := Int.ofNat_le.mpr hH
  have hTan (j : Fin 3) (hj : j ≠ i) : C.lower j = B.lower j ∧ C.upper j = B.upper j := by
    simp [C, HalfOpenLatticeBox.farLayerBox, HalfOpenLatticeBox.axisSlab, Function.update_of_ne hj]
  have hWidth (j : Fin 3) (hj : j ≠ i) :
      box.upper j - box.lower j = B.upper j - B.lower j - 2 * (D : ℤ) := by
    simp [box, oppositeReceiverFrameBox, hj]
    ring
  cases reverse
  · let W : FatFaceFrame cell D :=
      { lowerCell := false
        upperCell := true
        axis := i
        level := B.upper i
        box := box
        lowerFace := rfl
        upperFace := by simp [cell, C]
        boxLower := by simp [box, oppositeReceiverFrameBox]
        boxUpper := by simp [box, oppositeReceiverFrameBox]
        lowerDepth := by simp [cell, box, oppositeReceiverFrameBox]; omega
        upperDepth := by simp [cell, C, box, oppositeReceiverFrameBox]; omega
        inset := fun j hj => by simp [cell, box, oppositeReceiverFrameBox, hj, (hTan j hj).1, (hTan j hj).2] }
    exact ⟨⟨W, Or.inl ⟨rfl, rfl⟩⟩, rfl, rfl, hWidth⟩
  · let W : FatFaceFrame cell D :=
      { lowerCell := true
        upperCell := false
        axis := i
        level := B.lower i
        box := box
        lowerFace := by simp [cell, C]
        upperFace := rfl
        boxLower := by simp [box, oppositeReceiverFrameBox]
        boxUpper := by simp [box, oppositeReceiverFrameBox]
        lowerDepth := by simp [cell, C, box, oppositeReceiverFrameBox]; omega
        upperDepth := by simp [cell, box, oppositeReceiverFrameBox]; omega
        inset := fun j hj => by simp [cell, box, oppositeReceiverFrameBox, hj, (hTan j hj).1, (hTan j hj).2] }
    exact ⟨⟨W, Or.inr ⟨rfl, rfl⟩⟩, rfl, rfl, hWidth⟩

/-- Two physical frames at opposite receiver faces are disjoint once
the receiver depth contains their two insets. -/
theorem receiver_oppositeFrames_disjoint
    {V U : Type*} {cell : V → HalfOpenLatticeBox 3} {other : U → HalfOpenLatticeBox 3}
    {d e : ℕ} (W : FatFaceFrame cell d) (X : FatFaceFrame other e)
    (B : HalfOpenLatticeBox 3) (i : Fin 3) (reverse : Bool)
    (hW : W.axis = i) (hX : X.axis = i)
    (hWL : W.level = if reverse then B.upper i else B.lower i)
    (hXL : X.level = if reverse then B.lower i else B.upper i)
    (hDepth : (d : ℤ) + (e : ℤ) ≤ B.upper i - B.lower i) :
    Disjoint W.box.finsetCells X.box.finsetCells := by
  have hlu := W.boxLower
  have huu := W.boxUpper
  have hlv := X.boxLower
  have huv := X.boxUpper
  rw [hW, hWL] at hlu huu
  rw [hX, hXL] at hlv huv
  apply Finset.disjoint_left.mpr
  intro x hx hy
  have ha := (W.box.mem_finsetCells_iff x).mp hx i
  have hb := (X.box.mem_finsetCells_iff x).mp hy i
  cases reverse <;> simp at hlu huu hlv huv <;> omega

end ContinuousRectangleTilings
