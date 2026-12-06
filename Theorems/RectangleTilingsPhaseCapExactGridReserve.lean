import Theorems.RectangleTilingsPhaseAxisRotation
import Theorems.RectangleTilingsPositiveRoundedUnaryCaps

/-! A box that covers or avoids a literal phase cap has an exact cap
readback using its own lateral enclosure. -/

set_option autoImplicit false
set_option maxHeartbeats 3500000
noncomputable section

namespace ContinuousRectangleTilings

open scoped Classical

theorem tailPrismBox_sdiff_covering_boxes {ι : Type} (I : Finset ι)
    (R : ι → HalfOpenLatticeBox 3) (B : HalfOpenLatticeBox 2) (start : ℤ) (height : ℕ)
    (hShape : ∀ i ∈ I, ((R i).upper 0 ≤ start ∨ start + (height : ℤ) ≤ (R i).lower 0) ∨
      (R i).lower 0 ≤ start ∧ start + (height : ℤ) ≤ (R i).upper 0) :
    let active := I.filter fun i => (R i).lower 0 ≤ start ∧ start + (height : ℤ) ≤ (R i).upper 0
    let prism := fun C => (tailPrismBox start height C).finsetCells
    prism B \ I.biUnion (fun i => (R i).finsetCells) =
      prism B \ active.biUnion (fun i => prism (tailLatticeBox (R i))) := by
  intro active prism
  ext u
  simp only [Finset.mem_sdiff, Finset.mem_biUnion]
  constructor
  · rintro ⟨hu, hOld⟩
    refine ⟨hu, ?_⟩
    rintro ⟨i, hi, hv⟩
    obtain ⟨hI, hLo, hHi⟩ := Finset.mem_filter.mp hi
    change u ∈ (tailPrismBox start height (tailLatticeBox (R i))).finsetCells at hv
    rw [← tailPrismCells_box, mem_tailPrismCells] at hv
    apply hOld
    refine ⟨i, hI, ((R i).mem_finsetCells_iff u).mpr ?_⟩
    intro j
    refine Fin.cases ?_ (fun k => ?_) j
    · exact ⟨hLo.trans hv.1, hv.2.1.trans_le hHi⟩
    · exact ((tailLatticeBox (R i)).mem_finsetCells_iff _).mp hv.2.2 k
  · rintro ⟨hu, hReserve⟩
    refine ⟨hu, ?_⟩
    rintro ⟨i, hi, hv⟩
    change u ∈ (tailPrismBox start height B).finsetCells at hu
    rw [← tailPrismCells_box, mem_tailPrismCells] at hu
    have hCell := ((R i).mem_finsetCells_iff u).mp hv
    have h := hCell 0
    rcases hShape i hi with (hBelow | hAbove) | hCover
    · omega
    · omega
    · apply hReserve
      refine ⟨i, Finset.mem_filter.mpr ⟨hi, hCover⟩, ?_⟩
      change u ∈ (tailPrismBox start height (tailLatticeBox (R i))).finsetCells
      rw [← tailPrismCells_box, mem_tailPrismCells]
      exact ⟨hu.1, hu.2.1, ((tailLatticeBox (R i)).mem_finsetCells_iff _).mpr (fun k => hCell k.succ)⟩

theorem phaseCap_slab_cover_or_avoid {A R : HalfOpenLatticeBox 3} (axis : Fin 3)
    (lo hi : ℤ)
    (hLower : lo ≤ R.lower axis ∨ R.lower axis = A.lower axis ∧ lo ≤ R.upper axis)
    (hUpper : R.upper axis ≤ hi ∨ R.upper axis = A.upper axis ∧ R.lower axis ≤ hi) :
    ((R.upper axis ≤ A.lower axis ∨ lo ≤ R.lower axis) ∨
      R.lower axis ≤ A.lower axis ∧ lo ≤ R.upper axis) ∧
    ((R.upper axis ≤ hi ∨ A.upper axis ≤ R.lower axis) ∨
      R.lower axis ≤ hi ∧ A.upper axis ≤ R.upper axis) := by
  exact ⟨hLower.imp Or.inr (fun h => ⟨h.1.le, h.2⟩),
    hUpper.imp Or.inl (fun h => ⟨h.2, h.1.ge⟩)⟩

theorem SelectedLiteralPhaseWindow.rounded_cover_or_avoid {M : ℕ+} {A : HalfOpenLatticeBox 3}
    {r : CollectorPhaseGroup M} {pad : ℕ}
    (W : SelectedLiteralPhaseWindow A r pad) (raw E : HalfOpenLatticeBox 3)
    (own : Fin 3) (growth clearance : ℕ)
    (hClear : pad + (M : ℕ) + growth ≤ clearance) (hRaw : raw.IsNestedIn E) (hE : E.IsNestedIn A)
    (hWidth : ((pad + (M : ℕ) : ℕ) : ℤ) ≤ raw.upper r.1 - raw.lower r.1)
    (hGrow : raw.lower r.1 - E.lower r.1 < (growth : ℤ) ∧ E.upper r.1 - raw.upper r.1 < (growth : ℤ))
    (hMargins : ∀ j ≠ own,
      A.lower j + (clearance : ℤ) ≤ raw.lower j ∧ raw.upper j + (clearance : ℤ) ≤ A.upper j)
    (hBefore : raw.lower own = A.lower own ∨ (clearance : ℤ) ≤ raw.lower own - A.lower own)
    (hAfter : raw.upper own = A.upper own ∨ (clearance : ℤ) ≤ A.upper own - raw.upper own) :
    ((E.upper r.1 ≤ A.lower r.1 ∨ W.start ≤ E.lower r.1) ∨
      E.lower r.1 ≤ A.lower r.1 ∧ W.start ≤ E.upper r.1) ∧
    ((E.upper r.1 ≤ W.finish ∨ A.upper r.1 ≤ E.lower r.1) ∨
      E.lower r.1 ≤ W.finish ∧ A.upper r.1 ≤ E.upper r.1) := by
  have hSize : ((pad + (M : ℕ) + growth : ℕ) : ℤ) ≤ (clearance : ℤ) := Int.ofNat_le.mpr hClear
  have hL := W.lowerDepth
  have hU := W.upperDepth
  change A.upper r.1 - W.finish < ((pad + (M : ℕ) : ℕ) : ℤ) at hU
  have hl := (hRaw r.1).1
  have hu := (hRaw r.1).2.2
  have hlE := (hE r.1).1
  have huE := (hE r.1).2.2
  push_cast at hSize hL hU hWidth
  apply phaseCap_slab_cover_or_avoid r.1 W.start W.finish
  · by_cases he : r.1 = own
    · subst own
      rcases hBefore with hh | hh
      · right
        exact ⟨by omega, by omega⟩
      · exact Or.inl (by omega)
    · have hm := (hMargins r.1 he).1
      exact Or.inl (by omega)
  · by_cases he : r.1 = own
    · subst own
      rcases hAfter with hh | hh
      · right
        exact ⟨by omega, by omega⟩
      · exact Or.inl (by omega)
    · have hm := (hMargins r.1 he).2
      exact Or.inl (by omega)

end ContinuousRectangleTilings
