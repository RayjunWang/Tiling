import Theorems.RectangleTilingsBilateralInsetCapPartition
import Theorems.RectangleTilingsPhaseCapExactGridReserve
import Theorems.RectangleTilingsRawWholeFingerRooms

/-! The original phase cuts either meet the walls or leave full positive
caps. A full native enclosure covers either cap it enters. -/

set_option autoImplicit false
set_option maxHeartbeats 2900000

namespace ContinuousRectangleTilings

theorem SelectedLiteralPhaseWindow.capSideDepth_zero_or_pad {M : ℕ+} {A : HalfOpenLatticeBox 3}
    {r : CollectorPhaseGroup M} {pad : ℕ} (W : SelectedLiteralPhaseWindow A r pad)
    (hAxis : r.1 = 0) (upper : Bool) :
    let depth := phaseCapSideDepth A W.start W.finish upper
    depth = 0 ∨ pad ≤ depth := by
  intro depth
  cases upper
  · have hl := W.lowerAtWall
    have ha := W.startInside
    rw [hAxis] at hl ha
    change (W.start - A.lower 0).toNat = 0 ∨ pad ≤ (W.start - A.lower 0).toNat
    split at hl
    · exact Or.inl (by rw [hl, sub_self]; rfl)
    · have hc := Int.toNat_of_nonneg (sub_nonneg.mpr ha)
      exact Or.inr (Int.ofNat_le.mp (hc.symm ▸ hl))
  · have hu := W.upperAtWall
    have ha := W.finishInside
    change (if A.upper r.1 ≡ (r.2.val : ℤ) [ZMOD (M : ℤ)] then W.finish = A.upper r.1
      else (pad : ℤ) ≤ A.upper r.1 - W.finish) at hu
    change W.finish ≤ A.upper r.1 at ha
    rw [hAxis] at hu ha
    change (A.upper 0 - W.finish).toNat = 0 ∨ pad ≤ (A.upper 0 - W.finish).toNat
    split at hu
    · exact Or.inl (by rw [hu, sub_self]; rfl)
    · have hc := Int.toNat_of_nonneg (sub_nonneg.mpr ha)
      exact Or.inr (Int.ofNat_le.mp (hc.symm ▸ hu))

theorem RawWholeFingerGeometry.fullNative_capShape {κ : Type} {mesh bound capDepth period : ℕ}
    {A : HalfOpenLatticeBox 3} {physical room : κ → HalfOpenLatticeBox 3} {lo hi phase : ℤ}
    (G : RawWholeFingerGeometry mesh bound capDepth A physical room lo hi phase period)
    (E : κ → HalfOpenLatticeBox 3)
    (hEnd : ∀ i, (E i).lower 0 = (room i).lower 0 ∧ (E i).upper 0 = (room i).upper 0) :
    ∀ i,
      (((E i).upper 0 ≤ A.lower 0 ∨ lo ≤ (E i).lower 0) ∨
        (E i).lower 0 ≤ A.lower 0 ∧ lo ≤ (E i).upper 0) ∧
      (((E i).upper 0 ≤ hi ∨ A.upper 0 ≤ (E i).lower 0) ∨
        (E i).lower 0 ≤ hi ∧ A.upper 0 ≤ (E i).upper 0) := by
  intro i
  have hp := G.contains i 0
  have hA := G.inside i 0
  have hD := G.innerDepth i
  have hD' := (Int.natCast_nonneg mesh).trans hD
  have hl := le_max_left lo ((room i).lower 0)
  have hr := min_le_right hi ((room i).upper 0)
  have hmu := min_le_left hi ((room i).upper 0)
  have hml := le_max_right lo ((room i).lower 0)
  rw [(hEnd i).1, (hEnd i).2]
  apply phaseCap_slab_cover_or_avoid 0 lo hi
  · by_cases h : lo ≤ (room i).lower 0
    · exact Or.inl h
    · have he := ((G.lowerCap i).mp (lt_of_not_ge h)).1
      exact Or.inr ⟨by omega, by omega⟩
  · by_cases h : (room i).upper 0 ≤ hi
    · exact Or.inl h
    · have he := ((G.upperCap i).mp (lt_of_not_ge h)).1
      exact Or.inr ⟨by omega, by omega⟩

end ContinuousRectangleTilings

