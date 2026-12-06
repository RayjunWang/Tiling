import Theorems.RectangleTilingsArrayMachineRoomPlacement

/-! Reserve the actual periodic output rooms for the grid endpoints. -/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings.ProjectedArray

/-- Give every endpoint cohort a separate all-period room in its
assigned grid cell, preserving its two grid labels. -/
theorem exists_arrayGrid_endpointRooms
    (B : HalfOpenLatticeBox 3) (M : ℕ+) (width side margin n rows cols : ℕ)
    (row : Fin n → Fin rows) (col : Fin n → Fin cols)
    (hWidth : 2 * margin + side ≤ width)
    (hDepth : ((2 * margin + side + n * (side + margin) : ℕ) : ℤ) ≤ B.upper 2 - B.lower 2)
    (hRows : (rows : ℤ) * (width : ℤ) ≤ B.upper 0 - B.lower 0)
    (hCols : (cols : ℤ) * (width : ℤ) ≤ B.upper 1 - B.lower 1)
    (hSide : 0 < side) (hPeriod : (M : ℕ) ∣ side) :
    ∃ room : Fin n → HalfOpenLatticeBox 3,
      (∀ p j, (room p).upper j - (room p).lower j = (side : ℤ)) ∧
      (∀ p j, (M : ℤ) ∣ (room p).upper j - (room p).lower j) ∧
      (∀ p j (C : HalfOpenLatticeBox 3),
        (C = arrayGridStrip B 0 width (row p).val ∨ C = arrayGridStrip B 1 width (col p).val) →
        C.lower j + (margin : ℤ) ≤ (room p).lower j ∧
        (room p).upper j + (margin : ℤ) ≤ C.upper j) ∧
      Pairwise (fun p q => (room p).SeparatedBy (room q) (margin : ℤ)) := by
  let C (p : Fin n) := arrayGridCell B width (row p).val (col p).val
  let pitch := (side : ℤ) + (margin : ℤ)
  let lo (p : Fin n) (j : Fin 3) := (C p).lower j + (margin : ℤ) +
    if j = 2 then (p.val : ℤ) * pitch else 0
  let room (p : Fin n) : HalfOpenLatticeBox 3 := ⟨lo p, fun j => lo p j + (side : ℤ)⟩
  have hGap : (0 : ℤ) ≤ pitch := by dsimp [pitch]; positivity
  have hDepth' : ((2 : ℤ) * margin + side + (n : ℤ) * pitch) ≤ B.upper 2 - B.lower 2 := by
    simpa only [pitch, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] using hDepth
  have hInside (p : Fin n) (j : Fin 3) :
      (C p).lower j + (margin : ℤ) ≤ (room p).lower j ∧
      (room p).upper j + (margin : ℤ) ≤ (C p).upper j := by
    change _ ≤ lo p j ∧ lo p j + (side : ℤ) + (margin : ℤ) ≤ _
    dsimp only [lo]
    have hDims := arrayGridCell_width B width (row p).val (col p).val j
    change (C p).upper j - (C p).lower j = _ at hDims
    by_cases h : j = 2
    · simp only [h, if_true] at hDims ⊢
      have hp : (p.val : ℤ) ≤ (n : ℤ) := by omega
      have hMul := mul_le_mul_of_nonneg_right hp hGap
      have hPos := mul_nonneg (Int.natCast_nonneg p.val) hGap
      omega
    · simp only [h, if_false, add_zero] at hDims ⊢
      have hW : (2 : ℤ) * margin + side ≤ width := by exact_mod_cast hWidth
      omega
  have hBDepth : B.lower 2 ≤ B.upper 2 := by
    have h : (0 : ℤ) ≤ (2 : ℤ) * margin + side + (n : ℤ) * pitch := by positivity
    omega
  refine ⟨room, fun p j => add_sub_cancel_left (lo p j) (side : ℤ), ?_, ?_, ?_⟩
  · intro p j
    change (M : ℤ) ∣ lo p j + (side : ℤ) - lo p j
    rw [add_sub_cancel_left]
    exact Int.natCast_dvd_natCast.mpr hPeriod
  · intro p j G hG
    have hNest : (C p).IsNestedIn G := by
      rcases hG with rfl | rfl
      · exact arrayGridCell_nested_row B width _ _ cols (col p).isLt hCols hBDepth
      · exact arrayGridCell_nested_column B width _ _ rows (row p).isLt hRows hBDepth
    have h := hInside p j
    have hN := hNest j
    omega
  · have before (p q : Fin n) (h : p.val < q.val) :
        (room p).upper 2 + (margin : ℤ) ≤ (room q).lower 2 := by
      change lo p 2 + (side : ℤ) + (margin : ℤ) ≤ lo q 2
      have hIndex : (p.val : ℤ) + 1 ≤ (q.val : ℤ) := by omega
      have hMul := mul_le_mul_of_nonneg_right hIndex hGap
      rw [add_mul, one_mul] at hMul
      simp [lo, C, arrayGridCell, arrayGridStrip, HalfOpenLatticeBox.axisSlab]
      dsimp only [pitch] at hMul ⊢
      omega
    intro p q hne
    rcases lt_or_gt_of_ne (fun h : p.val = q.val => hne (Fin.ext h)) with hp | hq
    · exact ⟨2, Or.inl (before p q hp)⟩
    · exact ⟨2, Or.inr (before q p hq)⟩

end ContinuousRectangleTilings.ProjectedArray

