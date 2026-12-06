import Theorems.RectangleTilingsCapReceiverFootprints
import Theorems.RectangleTilingsPhaseCapOutletFamily

/-! Actual receivers placed inward from a complete family of cap prisms. -/

set_option autoImplicit false
set_option maxHeartbeats 2300000
noncomputable section

namespace ContinuousRectangleTilings

/-- Pairwise disjoint projected cap cells give disjoint source and
receiving prisms on opposite sides of their shared cut. Their exact
transverse margins avoid the complete foreign obstacle list. -/
theorem exists_capReceiverPrisms {ι κ : Type} (I : Finset ι) (C : ι → HalfOpenLatticeBox 2)
    (J : Finset κ) (O : κ → HalfOpenLatticeBox 2) (M side width margin : ℕ)
    (hM : 0 < M) (hSide : 0 < side)
    (hSmall : ∀ q ∈ J, ∃ j, (O q).upper j - (O q).lower j ≤ (width : ℤ))
    (hRoom : ∀ p ∈ I, ∀ j,
      2 * (PrivateColumnPlacement.lookupWidth 1 J.card M width side margin : ℤ) + (side : ℤ) + 2 * (margin : ℤ)
        ≤ (C p).upper j - (C p).lower j)
    (hPair : (I : Set ι).PairwiseDisjoint fun p => (C p).finsetCells)
    (cut : ℤ) (capHeight receiverHeight : ℕ) (capAbove : Bool) (phase : ι → Site 2) :
    let capStart := if capAbove then cut else cut - (capHeight : ℤ)
    let roomStart := if capAbove then cut - (receiverHeight : ℤ) else cut
    let cap (p : ι) := tailPrismBox capStart capHeight (C p)
    ∃ anchor : ι → Site 2,
      let foot (p : ι) := SparseDetours.square side (anchor p)
      let room (p : ι) := tailPrismBox roomStart receiverHeight (foot p)
      (∀ p ∈ I, ∀ j, (C p).lower j + (margin : ℤ) ≤ (foot p).lower j ∧
        (foot p).upper j + (margin : ℤ) ≤ (C p).upper j ∧ (foot p).lower j ≡ phase p j [ZMOD (M : ℤ)]) ∧
      (∀ p ∈ I, ∀ q ∈ J, (foot p).SeparatedBy (O q) (margin : ℤ)) ∧
      (∀ p ∈ I, ∀ q ∈ I, Disjoint (cap p).finsetCells (room q).finsetCells) ∧
      ((I : Set ι).PairwiseDisjoint fun p => (room p).finsetCells) ∧
      (∀ p ∈ I, FatRectangularFaceAdjacent (side : ℤ) (room p) (cap p)) := by
  intro capStart roomStart cap
  obtain ⟨anchor, hLoc, hAvoid, hSep⟩ :=
    exists_privateCapReceiverFootprints I C J O M side width margin hM hSide hSmall hRoom hPair phase
  let foot (p : ι) := SparseDetours.square side (anchor p)
  let room (p : ι) := tailPrismBox roomStart receiverHeight (foot p)
  have hEnds : (roomStart + (receiverHeight : ℤ) = capStart ∨ capStart + (capHeight : ℤ) = roomStart) := by
    cases capAbove
    · right
      simp [capStart, roomStart]
    · left
      simp [capStart, roomStart]
  refine ⟨anchor, hLoc, hAvoid, ?_, ?_, ?_⟩
  · intro p _ q _
    apply Finset.disjoint_left.mpr
    intro u hu hv
    change u ∈ (tailPrismBox capStart capHeight (C p)).finsetCells at hu
    change u ∈ (tailPrismBox roomStart receiverHeight (foot q)).finsetCells at hv
    rw [← tailPrismCells_box, mem_tailPrismCells] at hu hv
    rcases hEnds with h | h
    · exact hv.2.1.not_ge (h.trans_le hu.1)
    · exact hu.2.1.not_ge (h.trans_le hv.1)
  · intro p hp q hq hne
    apply Finset.disjoint_left.mpr
    intro u hu hv
    change u ∈ (tailPrismBox roomStart receiverHeight (foot p)).finsetCells at hu
    change u ∈ (tailPrismBox roomStart receiverHeight (foot q)).finsetCells at hv
    rw [← tailPrismCells_box, mem_tailPrismCells] at hu hv
    exact Finset.disjoint_left.mp ((hSep hp hq hne).disjoint_finsetCells (Int.natCast_nonneg _)) hu.2.2 hv.2.2
  · intro p hp
    refine ⟨0, hEnds, ?_⟩
    intro j hj
    obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hj
    have hc := hLoc p hp k
    change (C p).lower k + (margin : ℤ) ≤ (foot p).lower k ∧
      (foot p).upper k + (margin : ℤ) ≤ (C p).upper k ∧ _ at hc
    change (side : ℤ) ≤ min ((foot p).upper k) ((C p).upper k) -
      max ((foot p).lower k) ((C p).lower k)
    have hL : (C p).lower k ≤ (foot p).lower k := by omega
    have hU : (foot p).upper k ≤ (C p).upper k := by omega
    rw [min_eq_left hU, max_eq_left hL]
    simp [foot, SparseDetours.square]

end ContinuousRectangleTilings

