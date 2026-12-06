import Theorems.RectangleTilingsReceiverCellRefinement
import Theorems.RectangleTilingsForeignAnnularChart
import Theorems.RectangleTilingsFixedCapOutletRecoding

/-! Allocate actual late cap receivers in one coarse host cell with fat wings. -/

set_option autoImplicit false
set_option maxHeartbeats 4500000
noncomputable section

namespace ContinuousRectangleTilings

def lateCapReceiverPrefix (host receiver : HalfOpenLatticeBox 3) (axis : Fin 3)
    (reflected : Bool) (depth : ℕ) : HalfOpenLatticeBox 3 :=
  receiver.axisSlab axis (if reflected then host.upper axis - (depth : ℤ) else host.lower axis)
    (if reflected then host.upper axis else host.lower axis + (depth : ℤ))

def lateCapReceiverTailChoice (axis : Fin 3) (reflected : Bool) : Fin 3 → Option Bool :=
  Function.update (fun _ => none) axis (some (!reflected))

structure LateCapReceiverCellGeometry (wing : ℕ) (host receiver late : HalfOpenLatticeBox 3)
    (axis : Fin 3) (reflected : Bool) : Prop where
  nested : late.IsNestedIn host
  width : ∀ j, (wing : ℤ) ≤ late.upper j - late.lower j
  lower : ∀ j, late.lower j - host.lower j = 0 ∨ (wing : ℤ) ≤ late.lower j - host.lower j
  upper : ∀ j, host.upper j - late.upper j = 0 ∨ (wing : ℤ) ≤ host.upper j - late.upper j
  tangent : ∀ j ≠ axis, late.lower j = receiver.lower j ∧ late.upper j = receiver.upper j
  freeGap : ∀ j side, j ≠ axis ∨ side = reflected →
    if side then (wing : ℤ) ≤ late.lower j - host.lower j else (wing : ℤ) ≤ host.upper j - late.upper j
  nearFace : if reflected then late.upper axis = host.upper axis else late.lower axis = host.lower axis

theorem lateCapReceiverPrefix_geometry (wing depth tail : ℕ) (host receiver : HalfOpenLatticeBox 3)
    (axis : Fin 3) (reflected : Bool) (hDepth : wing ≤ depth) (hTail : wing ≤ tail)
    (hRoom : ((depth + tail : ℕ) : ℤ) ≤ host.upper axis - host.lower axis)
    (hWidth : ∀ j ≠ axis, (wing : ℤ) ≤ receiver.upper j - receiver.lower j)
    (hLower : ∀ j ≠ axis, (wing : ℤ) ≤ receiver.lower j - host.lower j)
    (hUpper : ∀ j ≠ axis, (wing : ℤ) ≤ host.upper j - receiver.upper j) :
    LateCapReceiverCellGeometry wing host receiver (lateCapReceiverPrefix host receiver axis reflected depth) axis reflected := by
  have hd := Int.ofNat_le.mpr hDepth
  have ht := Int.ofNat_le.mpr hTail
  push_cast at hRoom
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro j
    by_cases hj : j = axis
    · subst j
      cases reflected <;>
        simp only [lateCapReceiverPrefix, HalfOpenLatticeBox.axisSlab, Function.update_self,
          Bool.false_eq_true, if_false, if_true] <;> exact ⟨by omega, by omega, by omega⟩
    · have hw := hWidth j hj
      have hl := hLower j hj
      have hu := hUpper j hj
      simp only [lateCapReceiverPrefix, HalfOpenLatticeBox.axisSlab, Function.update_of_ne hj]
      exact ⟨by omega, by omega, by omega⟩
  · intro j
    by_cases hj : j = axis
    · subst j
      cases reflected <;>
        simp only [lateCapReceiverPrefix, HalfOpenLatticeBox.axisSlab, Function.update_self,
          Bool.false_eq_true, if_false, if_true] <;> omega
    · simpa only [lateCapReceiverPrefix, HalfOpenLatticeBox.axisSlab, Function.update_of_ne hj] using hWidth j hj
  · intro j
    by_cases hj : j = axis
    · subst j
      cases reflected <;>
        simp only [lateCapReceiverPrefix, HalfOpenLatticeBox.axisSlab, Function.update_self,
          Bool.false_eq_true, if_false, if_true]
      · exact Or.inl (by omega)
      · exact Or.inr (by omega)
    · exact Or.inr (by
        simpa only [lateCapReceiverPrefix, HalfOpenLatticeBox.axisSlab, Function.update_of_ne hj] using hLower j hj)
  · intro j
    by_cases hj : j = axis
    · subst j
      cases reflected <;>
        simp only [lateCapReceiverPrefix, HalfOpenLatticeBox.axisSlab, Function.update_self,
          Bool.false_eq_true, if_false, if_true]
      · exact Or.inr (by omega)
      · exact Or.inl (by omega)
    · exact Or.inr (by
        simpa only [lateCapReceiverPrefix, HalfOpenLatticeBox.axisSlab, Function.update_of_ne hj] using hUpper j hj)
  · intro j hj
    simp only [lateCapReceiverPrefix, HalfOpenLatticeBox.axisSlab, Function.update_of_ne hj]
    exact ⟨True.intro, True.intro⟩
  · intro j side hSide
    by_cases hj : j = axis
    · subst j
      have hs : side = reflected := hSide.resolve_left (by simp)
      subst side
      cases reflected <;>
        simp only [lateCapReceiverPrefix, HalfOpenLatticeBox.axisSlab, Function.update_self,
          Bool.false_eq_true, if_false, if_true] <;> omega
    · cases side
      · simpa only [lateCapReceiverPrefix, HalfOpenLatticeBox.axisSlab, Function.update_of_ne hj,
          Bool.false_eq_true, if_false] using hUpper j hj
      · simpa only [lateCapReceiverPrefix, HalfOpenLatticeBox.axisSlab, Function.update_of_ne hj,
          if_true] using hLower j hj
  · cases reflected <;> simp [lateCapReceiverPrefix, HalfOpenLatticeBox.axisSlab]

theorem LateCapReceiverCellGeometry.nonspanning {wing : ℕ} {host receiver late : HalfOpenLatticeBox 3}
    {axis : Fin 3} {reflected : Bool} (G : LateCapReceiverCellGeometry wing host receiver late axis reflected)
    (hWing : 0 < wing) : ProjectedRodExterior.NonspanningTwo host late := by
  have hw : (0 : ℤ) < wing := Int.natCast_pos.mpr hWing
  have hLeft (j : Fin 3) (hj : j ≠ axis) : host.lower j < late.lower j := by
    have hh := G.freeGap j true (Or.inl hj)
    change (wing : ℤ) ≤ late.lower j - host.lower j at hh
    omega
  refine ⟨axis.succAbove 0, axis.succAbove 1, ?_, Or.inl ?_, Or.inl ?_⟩
  · intro he
    have hh : (0 : Fin 2) = 1 := Fin.succAbove_right_injective he
    exact (by decide : (0 : Fin 2) ≠ 1) hh
  · exact hLeft _ (Fin.succAbove_ne axis 0)
  · exact hLeft _ (Fin.succAbove_ne axis 1)

theorem LateCapReceiverCellGeometry.free_face {wing : ℕ} {host receiver late : HalfOpenLatticeBox 3}
    {axis : Fin 3} {reflected : Bool} (G : LateCapReceiverCellGeometry wing host receiver late axis reflected)
    (hWing : 0 < wing) (j : Fin 3) (side : Bool) (hSide : j ≠ axis ∨ side = reflected) :
    ∀ x ∈ host.finsetCells, (if side then x j = host.lower j else x j + 1 = host.upper j) →
      x ∈ host.finsetCells \ late.finsetCells := by
  intro x hx hFace
  refine Finset.mem_sdiff.mpr ⟨hx, ?_⟩
  intro hLate
  have hh := (late.mem_finsetCells_iff x).mp hLate j
  have hg := G.freeGap j side hSide
  have hw : (0 : ℤ) < wing := Int.natCast_pos.mpr hWing
  cases side <;> simp only [Bool.false_eq_true, if_false, if_true] at hFace hg <;> omega

theorem LateCapReceiverCellGeometry.exists_annularPatch {wing : ℕ} {host receiver late : HalfOpenLatticeBox 3}
    {axis : Fin 3} {reflected : Bool} (G : LateCapReceiverCellGeometry wing host receiver late axis reflected)
    (hWing : 0 < wing) :
    ∃ A : ExteriorFatChart wing (host.finsetCells \ late.finsetCells), A.count ≤ 27 ∧
      ∀ c, AnnularGridValid host late c → ∃ v, A.cell v = annularGridCell host late c :=
  exists_foreignAnnularChart_with_cells host late wing (Int.natCast_pos.mpr hWing)
    G.nested G.width G.lower G.upper (G.nonspanning hWing)

theorem LateCapReceiverCellGeometry.tail_valid {wing : ℕ} {host receiver late : HalfOpenLatticeBox 3}
    {axis : Fin 3} {reflected : Bool} (G : LateCapReceiverCellGeometry wing host receiver late axis reflected)
    (hWing : 0 < wing) : AnnularGridValid host late (lateCapReceiverTailChoice axis reflected) := by
  have hw : (0 : ℤ) < wing := Int.natCast_pos.mpr hWing
  refine ⟨?_, ⟨axis, by simp [lateCapReceiverTailChoice]⟩⟩
  intro j
  by_cases hj : j = axis
  · subst j
    have hh := G.freeGap axis reflected (Or.inr rfl)
    cases reflected <;>
      simp only [lateCapReceiverTailChoice, Function.update_self, annularGridCell, annularGridInterval,
        Bool.not_false, Bool.not_true, Bool.false_eq_true, if_false, if_true] at hh ⊢ <;> omega
  · have hh := G.width j
    simpa only [lateCapReceiverTailChoice, Function.update_of_ne hj, annularGridCell, annularGridInterval]
      using (show late.lower j < late.upper j by omega)

/-- The full literal receiving layer fits in the retained far annular
cell. Its tangential endpoints agree with the unchanged receiver. -/
theorem lateCapReceiverPrefix_receivingBox_subset_tail
    (depth tail : ℕ) (host receiver : HalfOpenLatticeBox 3) (axis : Fin 3) (reflected : Bool)
    (hRoom : ((depth + tail : ℕ) : ℤ) ≤ host.upper axis - host.lower axis)
    (hNear : if reflected then receiver.lower axis = host.upper axis else receiver.upper axis = host.lower axis)
    {P : Finset (Box 3)} {M a K gap : ℕ}
    (X : ExteriorReceiver P M a K gap
      (receiverExtensionEnclosure receiver (lateCapReceiverPrefix host receiver axis reflected depth) axis))
    (hAxis : X.axis = axis) (hReflected : X.reflected = reflected) (hHeight : X.height ≤ tail) :
    X.receivingBox.finsetCells ⊆
      (annularGridCell host (lateCapReceiverPrefix host receiver axis reflected depth)
        (lateCapReceiverTailChoice axis reflected)).finsetCells := by
  have hh := Int.ofNat_le.mpr hHeight
  push_cast at hRoom
  have hFar : if reflected then
      (receiverExtensionEnclosure receiver (lateCapReceiverPrefix host receiver axis reflected depth) axis).lower axis =
        (lateCapReceiverPrefix host receiver axis reflected depth).lower axis else
      (receiverExtensionEnclosure receiver (lateCapReceiverPrefix host receiver axis reflected depth) axis).upper axis =
        (lateCapReceiverPrefix host receiver axis reflected depth).upper axis := by
    cases reflected <;>
      simp only [Bool.false_eq_true, if_false, if_true, receiverExtensionEnclosure, lateCapReceiverPrefix,
        HalfOpenLatticeBox.axisSlab, Function.update_self] at hNear ⊢
    · rw [hNear]
      exact max_eq_right (by omega)
    · rw [hNear]
      exact min_eq_right (by omega)
  intro u hu
  have hU := (X.receivingBox.mem_finsetCells_iff u).mp hu
  apply (HalfOpenLatticeBox.mem_finsetCells_iff _ u).mpr
  intro j
  by_cases hj : j = axis
  · subst j
    have hn := hU axis
    cases reflected <;>
      simp only [Bool.false_eq_true, if_false, if_true] at hFar <;>
      simp only [ExteriorReceiver.receivingBox, hAxis, hReflected, HalfOpenLatticeBox.farLayerBox,
        HalfOpenLatticeBox.axisSlab, Function.update_self, Bool.false_eq_true, if_false, if_true] at hn <;>
      rw [hFar] at hn <;>
      simp only [lateCapReceiverTailChoice, Function.update_self, annularGridCell, annularGridInterval,
        Bool.not_false, Bool.not_true, lateCapReceiverPrefix, HalfOpenLatticeBox.axisSlab,
        Function.update_self, Bool.false_eq_true, if_false, if_true] at hn ⊢ <;> exact ⟨by omega, by omega⟩
  · have hn := hU j
    simpa only [ExteriorReceiver.receivingBox, hAxis, hReflected, HalfOpenLatticeBox.farLayerBox,
      HalfOpenLatticeBox.axisSlab, Function.update_of_ne hj, receiverExtensionEnclosure,
      lateCapReceiverPrefix, lateCapReceiverTailChoice, annularGridCell, annularGridInterval] using hn

theorem lateCapReceiverPrefix_output_subset_tail
    (depth tail : ℕ) (host receiver : HalfOpenLatticeBox 3) (axis : Fin 3) (reflected : Bool)
    (hRoom : ((depth + tail : ℕ) : ℤ) ≤ host.upper axis - host.lower axis)
    (hNear : if reflected then receiver.lower axis = host.upper axis else receiver.upper axis = host.lower axis)
    {P : Finset (Box 3)} {M a K gap : ℕ}
    (X : ExteriorReceiver P M a K gap
      (receiverExtensionEnclosure receiver (lateCapReceiverPrefix host receiver axis reflected depth) axis))
    (hAxis : X.axis = axis) (hReflected : X.reflected = reflected) (hHeight : X.height ≤ tail) :
    X.output ⊆ (annularGridCell host (lateCapReceiverPrefix host receiver axis reflected depth)
      (lateCapReceiverTailChoice axis reflected)).finsetCells :=
  X.output_subset_receivingBox.trans
    (lateCapReceiverPrefix_receivingBox_subset_tail depth tail host receiver axis reflected hRoom hNear X hAxis hReflected hHeight)

end ContinuousRectangleTilings
