import Theorems.RectangleTilingsArrayEndpointRoomSlots
import Theorems.RectangleTilingsUniformProtectedFinalCap

/-! Choose a shared physical array-machine room with all prescribed endpoint cells. -/

set_option autoImplicit false
set_option maxHeartbeats 2400000
noncomputable section

namespace ContinuousRectangleTilings.ProjectedArray

/-- The geometry is chosen before placing any individual array atom.
Every numbered endpoint cell has an actual periodic room inside both
its assigned row and its assigned column. -/
theorem exists_clearArrayMachineEndpointGrid {ι : Type*}
    (ambient : HalfOpenLatticeBox 3) (I : Finset ι) (O : ι → HalfOpenLatticeBox 3)
    (M : ℕ+) (rows cols width depth side margin outerMargin gap bound n : ℕ)
    (row : Fin n → Fin rows) (col : Fin n → Fin cols)
    (hRows : 0 < rows) (hCols : 0 < cols) (hWidth : 0 < width)
    (hDepth : 0 < depth) (hWP : (M : ℕ) ∣ width) (hDP : (M : ℕ) ∣ depth)
    (hSide : 0 < side) (hSP : (M : ℕ) ∣ side)
    (hSize : 2 * margin + side ≤ width)
    (hDepthSize : 2 * margin + side + n * (side + margin) ≤ depth)
    (hOrdered : ∀ p ∈ I, ∀ j, (O p).lower j ≤ (O p).upper j)
    (hShort : ∀ p ∈ I, ∃ j, (O p).upper j - (O p).lower j ≤ (bound : ℤ)) :
    let length : Fin 3 → ℕ := ![rows * width, cols * width, depth]
    (∀ j, ((((I.card + 1) * ((length j + bound + 2 * gap + 1) * (M : ℕ)) : ℕ)) : ℤ)
      + 2 * (outerMargin : ℤ) ≤ ambient.upper j - ambient.lower j) →
    ∃ B : HalfOpenLatticeBox 3, ∃ cell : Fin n → HalfOpenLatticeBox 3,
      B.IsNestedIn ambient ∧
      (∀ j, B.upper j - B.lower j = (length j : ℤ)) ∧
      (∀ j, ambient.lower j + (outerMargin : ℤ) ≤ B.lower j ∧
        B.upper j + (outerMargin : ℤ) ≤ ambient.upper j) ∧
      (∀ p ∈ I, B.SeparatedBy (O p) (gap : ℤ)) ∧
      (∀ p j, (cell p).upper j - (cell p).lower j = (side : ℤ)) ∧
      (∀ p, (cell p).IsNestedIn B) ∧
      (∀ p j (S : HalfOpenLatticeBox 3), (S = arrayGridStrip B 0 width (row p).val ∨
        S = arrayGridStrip B 1 width (col p).val) →
        S.lower j + (margin : ℤ) ≤ (cell p).lower j ∧ (cell p).upper j + (margin : ℤ) ≤ S.upper j) ∧
      Pairwise (fun p q => (cell p).SeparatedBy (cell q) (margin : ℤ)) := by
  intro length hAvailable
  have hLength (j : Fin 3) : 0 < length j ∧ (M : ℕ) ∣ length j := by
    fin_cases j
    · exact ⟨Nat.mul_pos hRows hWidth, hWP.trans (dvd_mul_left _ _)⟩
    · exact ⟨Nat.mul_pos hCols hWidth, hWP.trans (dvd_mul_left _ _)⟩
    · exact ⟨hDepth, hDP⟩
  obtain ⟨B, hMargin, hDims, _, hClear⟩ := exists_periodicRoom_avoiding_shortSides ambient I O M length
    bound outerMargin gap hLength hOrdered hShort hAvailable
  have hN (j : Fin 3) : ambient.lower j ≤ B.lower j ∧ B.lower j ≤ B.upper j ∧ B.upper j ≤ ambient.upper j := by
    have hm := hMargin j
    have hw := hDims j
    have hn : (0 : ℤ) ≤ length j := Int.natCast_nonneg _
    have hO : (0 : ℤ) ≤ outerMargin := Int.natCast_nonneg _
    exact ⟨by omega, by omega, by omega⟩
  have hBDepth : ((2 * margin + side + n * (side + margin) : ℕ) : ℤ) ≤ B.upper 2 - B.lower 2 :=
    (Int.ofNat_le.mpr hDepthSize).trans (hDims 2).symm.le
  have hBRows : (rows : ℤ) * (width : ℤ) ≤ B.upper 0 - B.lower 0 := by
    simpa only [Nat.cast_mul] using (hDims 0).symm.le
  have hBCols : (cols : ℤ) * (width : ℤ) ≤ B.upper 1 - B.lower 1 := by
    simpa only [Nat.cast_mul] using (hDims 1).symm.le
  obtain ⟨cell, hSide', _, hSlots, hSep⟩ :=
    exists_arrayGrid_endpointRooms B M width side margin n rows cols row col hSize hBDepth hBRows hBCols hSide hSP
  refine ⟨B, cell, hN, hDims, hMargin, hClear, hSide', ?_, hSlots, hSep⟩
  intro p j
  have h := hSlots p j (arrayGridStrip B 0 width (row p).val) (Or.inl rfl)
  have hs := hSide' p j
  have hN' := hN j
  have hm : (0 : ℤ) ≤ margin := Int.natCast_nonneg _
  by_cases he : j = 0
  · subst j
    simp only [arrayGridStrip, HalfOpenLatticeBox.axisSlab, Function.update_self] at h
    have hLeft : (0 : ℤ) ≤ ((row p).val : ℤ) * (width : ℤ) := by positivity
    have hP : ((row p).val + 1 : ℕ) ≤ rows := (row p).isLt
    have hRight := mul_le_mul_of_nonneg_right (Int.ofNat_le.mpr hP : (((row p).val + 1 : ℕ) : ℤ) ≤ rows)
      (Int.natCast_nonneg width)
    push_cast at hRight
    exact ⟨by omega, by omega, by omega⟩
  · simp only [arrayGridStrip, HalfOpenLatticeBox.axisSlab, Function.update_of_ne he] at h
    exact ⟨by omega, by omega, by omega⟩

end ContinuousRectangleTilings.ProjectedArray
