import Theorems.RectangleTilingsCapReceiverPrisms
import Theorems.RectangleTilingsPhaseAxisRotation

/-! Split a literal cap into full-depth prisms with private inward receivers. -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section

namespace ContinuousRectangleTilings

/-- Cover the actual cap away from the reserved protrusions. The prism
thickness is given at the outset and the required room appears solely in
the transverse grid widths. Every receiving prism lies on the inward side. -/
theorem exists_phaseCapSidePrisms {ι κ : Type} (B : HalfOpenLatticeBox 2)
    (I : Finset ι) (O : ι → HalfOpenLatticeBox 2) (levels : Fin 2 → Finset ℤ) (N fat : ℕ)
    (hCount : ∀ j, (levels j).card ≤ N)
    (hB : ∀ j, B.lower j ∈ levels j ∧ B.upper j ∈ levels j)
    (hO : ∀ p ∈ I, ∀ j, (O p).lower j ∈ levels j ∧ (O p).upper j ∈ levels j)
    (hGap : ∀ j x y, x ∈ levels j → y ∈ levels j → x < y → (fat : ℤ) ≤ y - x)
    (J : Finset κ) (foreign : κ → HalfOpenLatticeBox 2) (M side width margin : ℕ)
    (hM : 0 < M) (hSide : 0 < side)
    (hSmall : ∀ q ∈ J, ∃ j, (foreign q).upper j - (foreign q).lower j ≤ (width : ℤ))
    (hSpace : 2 * (PrivateColumnPlacement.lookupWidth 1 J.card M width side margin : ℤ) +
      (side : ℤ) + 2 * (margin : ℤ) ≤ fat)
    (cut : ℤ) (capHeight roomHeight : ℕ) (capAbove : Bool) (phase : Site 2)
    (hPositive : 0 < capHeight) :
    let capStart := if capAbove then cut else cut - (capHeight : ℤ)
    let roomStart := if capAbove then cut - (roomHeight : ℤ) else cut
    let whole := (tailPrismBox capStart capHeight B).finsetCells
    let reserved := I.biUnion fun p => (tailPrismBox capStart capHeight (O p)).finsetCells
    ∃ cells : Finset (HalfOpenLatticeBox 2), cells.card ≤ (N * N) ^ 2 ∧
      ∃ anchor : HalfOpenLatticeBox 2 → Site 2,
      let foot (C : HalfOpenLatticeBox 2) := SparseDetours.square side (anchor C)
      let cap (C : HalfOpenLatticeBox 2) := tailPrismBox capStart capHeight C
      let room (C : HalfOpenLatticeBox 2) := tailPrismBox roomStart roomHeight (foot C)
      (∀ C ∈ cells, ∀ j, (fat : ℤ) ≤ C.upper j - C.lower j) ∧
      (∀ C ∈ cells, ∀ j, B.lower j ≤ C.lower j ∧ C.upper j ≤ B.upper j) ∧
      (∀ C ∈ cells, ∀ j, C.lower j + (margin : ℤ) ≤ (foot C).lower j ∧
        (foot C).upper j + (margin : ℤ) ≤ C.upper j ∧ (foot C).lower j ≡ phase j [ZMOD (M : ℤ)]) ∧
      (∀ C ∈ cells, ∀ q ∈ J, (foot C).SeparatedBy (foreign q) (margin : ℤ)) ∧
      (∀ C ∈ cells, ∀ D ∈ cells, Disjoint (cap C).finsetCells (room D).finsetCells) ∧
      ((cells : Set (HalfOpenLatticeBox 2)).PairwiseDisjoint fun C => (cap C).finsetCells) ∧
      ((cells : Set (HalfOpenLatticeBox 2)).PairwiseDisjoint fun C => (room C).finsetCells) ∧
      (∀ C ∈ cells, FatRectangularFaceAdjacent (side : ℤ) (room C) (cap C)) ∧
      cells.biUnion (fun C => (cap C).finsetCells) = whole \ reserved := by
  classical
  intro capStart roomStart whole reserved
  obtain ⟨cells, hCard, hCover, hDisj, hWidth⟩ :=
    exists_boxExteriorGridCover B I O levels N fat hCount hB hO hGap
  have hRoom (C : HalfOpenLatticeBox 2) (hC : C ∈ cells) (j : Fin 2) :
      2 * (PrivateColumnPlacement.lookupWidth 1 J.card M width side margin : ℤ)
        + (side : ℤ) + 2 * (margin : ℤ) ≤ C.upper j - C.lower j :=
    hSpace.trans ((hWidth C hC).2 j)
  obtain ⟨anchor, hLoc, hAvoid, hApart, hRoomPair, hFace⟩ :=
    exists_capReceiverPrisms cells id J foreign M side width margin hM hSide hSmall hRoom hDisj
      cut capHeight roomHeight capAbove (fun _ => phase)
  let cap (C : HalfOpenLatticeBox 2) := tailPrismBox capStart capHeight C
  have hMem (C : HalfOpenLatticeBox 2) (u : Site 3) :
      u ∈ (cap C).finsetCells ↔
        capStart ≤ u 0 ∧ u 0 < capStart + (capHeight : ℤ) ∧ (fun j => u j.succ) ∈ C.finsetCells := by
    unfold cap
    rw [← tailPrismCells_box, mem_tailPrismCells]
  refine ⟨cells, hCard, anchor, fun C hC => (hWidth C hC).2, ?_, hLoc, hAvoid, hApart, ?_, hRoomPair, hFace, ?_⟩
  · intro C hC j
    have hNest : C.IsNestedIn B := by
      apply HalfOpenLatticeBox.isNestedIn_of_nonempty_box_subset
      · exact fun k => (hWidth C hC).1 k |>.2.2.1
      · intro u hu
        have hm : u ∈ cells.biUnion HalfOpenLatticeBox.finsetCells := Finset.mem_biUnion.mpr ⟨C, hC, hu⟩
        rw [hCover] at hm
        exact (Finset.mem_sdiff.mp hm).1
    exact ⟨(hNest j).1, (hNest j).2.2⟩
  · intro C hC D hD hn
    exact Finset.disjoint_left.mpr (fun u hu hv =>
      Finset.disjoint_left.mp (hDisj hC hD hn) ((hMem C u).mp hu).2.2 ((hMem D u).mp hv).2.2)
  · change cells.biUnion (fun C => (cap C).finsetCells) =
      (cap B).finsetCells \ I.biUnion (fun p => (cap (O p)).finsetCells)
    ext u
    simp only [Finset.mem_sdiff, Finset.mem_biUnion, hMem]
    let v : Site 2 := fun j => u j.succ
    have hV := Finset.ext_iff.mp hCover v
    simp only [Finset.mem_biUnion, Finset.mem_sdiff] at hV
    constructor
    · rintro ⟨C, hC, hl, hh, hc⟩
      obtain ⟨hb, ha⟩ := hV.mp ⟨C, hC, hc⟩
      exact ⟨⟨hl, hh, hb⟩, fun ⟨p, hp, _, _, hv⟩ => ha ⟨p, hp, hv⟩⟩
    · rintro ⟨⟨hl, hh, hb⟩, ha⟩
      obtain ⟨C, hC, hv⟩ := hV.mpr ⟨hb, fun ⟨p, hp, hv⟩ => ha ⟨p, hp, hl, hh, hv⟩⟩
      exact ⟨C, hC, hl, hh, hv⟩

end ContinuousRectangleTilings

