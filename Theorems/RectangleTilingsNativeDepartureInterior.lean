import Theorems.RectangleTilingsBoundaryReceiverTemplates
import Theorems.RectangleTilingsDepartureReceivers

/-! Raw native departures remain strictly inside both cap cuts. -/

set_option autoImplicit false
set_option maxHeartbeats 3000000
noncomputable section

namespace ContinuousRectangleTilings

theorem RawWholeFingerGeometry.departure_strict_normal_bounds {κ ι : Type} [Fintype κ]
    {mesh : ℕ+} {bound capDepth normalPeriod : ℕ} {ambient : HalfOpenLatticeBox 3}
    {physical room : κ → HalfOpenLatticeBox 3} {lo hi phase : ℤ}
    (G : RawWholeFingerGeometry mesh bound capDepth ambient physical room lo hi phase normalPeriod)
    {J : Finset ι} {R : ι → HalfOpenLatticeBox 3} {normal : ι → Fin 3} {own : κ → ι}
    {N rodCount gap margin length : ℕ} {q : κ → Site 2} {y : κ → ℤ} {level spineY : ℤ}
    (S : PrivateWrapper.SelectedPlacement J (nativeRoomBase room) R normal own
      (nativeRoomStart room) (nativeRoomHeight room) (RodPrivateColumns.transverse ambient) lo hi phase
      N rodCount mesh (wholeFingerWidth bound mesh capDepth) mesh gap margin length q y level spineY)
    (hMargin : 0 < margin) (i : κ) :
    lo < (nativeDepartureColumn mesh room q level length i).lower 0 ∧
      (nativeDepartureColumn mesh room q level length i).upper 0 < hi := by
  have hm : (0 : ℤ) < margin := Int.natCast_pos.mpr hMargin
  have hLevel : lo < level := by have hh := S.commonLower; omega
  have hFinish : level + (length : ℤ) < hi := by have hh := S.commonUpper; omega
  have hPos : (0 : ℤ) < mesh := Int.natCast_pos.mpr mesh.pos
  have hInner := G.innerDepth i
  have hMax := le_max_right lo ((room i).lower 0)
  have hMaxLo := le_max_left lo ((room i).lower 0)
  have hMin := min_le_left hi ((room i).upper 0)
  have hMinHi := min_le_right hi ((room i).upper 0)
  have hStart : nativeRoomStart room i = (room i).lower 0 := rfl
  have hEnd : nativeRoomStart room i + (nativeRoomHeight room i : ℤ) = (room i).upper 0 := by
    rw [G.source_height_cast]
    dsimp [nativeRoomStart]
    omega
  simp only [nativeDepartureColumn, tailPrismBox, Fin.cons_zero,
    PrivateWrapper.columnHeight_cast, PrivateWrapper.columnStart, PrivateWrapper.columnFinish,
    Nat.cast_zero, add_zero]
  by_cases hb : level + (length : ℤ) ≤ nativeRoomStart room i
  · simp only [PrivateWrapper.departure, if_pos hb]
    have hs : level ≤ nativeRoomStart room i := by omega
    rw [min_eq_right hs, max_eq_left hb]
    exact ⟨hLevel, by omega⟩
  · have hAfter : nativeRoomStart room i + (nativeRoomHeight room i : ℤ) ≤ level := by
      rcases S.commonNative i with hh | hh <;> omega
    have hAfter' : nativeRoomStart room i + (nativeRoomHeight room i : ℤ) ≤ level + (length : ℤ) := by omega
    simp only [PrivateWrapper.departure, if_neg hb]
    rw [min_eq_left hAfter, max_eq_right hAfter']
    exact ⟨by omega, by omega⟩

theorem ExteriorFatChart.not_boundaryHostCell_of_strict {coarse : ℤ} {region : Finset (Site 3)}
    (A : ExteriorFatChart coarse region) (ambient : HalfOpenLatticeBox 3) (axis : Fin 3)
    (reflected : Bool) (v : Fin A.count)
    (hLower : ambient.lower axis < (A.cell v).lower axis)
    (hUpper : (A.cell v).upper axis < ambient.upper axis) :
    v ∉ boundaryHostCells A ambient axis reflected := by
  intro hv
  have hh := (mem_boundaryHostCells A ambient axis reflected v).mp hv
  cases reflected <;> simp only [Bool.false_eq_true, if_false, if_true] at hh <;> omega

end ContinuousRectangleTilings
