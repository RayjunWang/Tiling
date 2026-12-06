import Theorems.RectangleTilingsInsetLiteralCapPartition
import Theorems.RectangleTilingsPhaseCapWrapperCharge

/-! Use the original two phase slices, with no extra source when a slice
has zero depth. The two actual corner catalogues remain distinct. -/

set_option autoImplicit false
set_option maxHeartbeats 4000000
noncomputable section

namespace ContinuousRectangleTilings

open scoped Classical

def phaseCapSideDepth (A : HalfOpenLatticeBox 3) (lo hi : ℤ) (upper : Bool) : ℕ :=
  (if upper then A.upper 0 - hi else lo - A.lower 0).toNat

def phaseCapSideCut (lo hi : ℤ) (upper : Bool) : ℤ := if upper then hi else lo

theorem phaseCapSide_box_eq_slab (A : HalfOpenLatticeBox 3) (lo hi : ℤ)
    (hLo : A.lower 0 ≤ lo) (hHi : hi ≤ A.upper 0) (upper : Bool) :
    inwardCapPrism (phaseCapSideCut lo hi upper) (phaseCapSideDepth A lo hi upper) (!upper) (tailLatticeBox A) =
      if upper then A.axisSlab 0 hi (A.upper 0) else A.axisSlab 0 (A.lower 0) lo := by
  have hL := Int.toNat_of_nonneg (sub_nonneg.mpr hLo)
  have hU := Int.toNat_of_nonneg (sub_nonneg.mpr hHi)
  cases upper
  · simp only [phaseCapSideCut, phaseCapSideDepth, inwardCapPrism, Bool.false_eq_true,
      Bool.not_false, if_false, if_true, tailPrismBox_tailLatticeBox, hL]
    congr 1 <;> omega
  · simp only [phaseCapSideCut, phaseCapSideDepth, inwardCapPrism, Bool.false_eq_true,
      Bool.not_true, if_false, if_true, tailPrismBox_tailLatticeBox, hU]
    congr 1 <;> omega

private theorem capPartition_corner_union {ι : Type} {P : Finset (Box 3)}
    {A B : HalfOpenLatticeBox 2} {I : Finset ι} {R : ι → HalfOpenLatticeBox 3}
    {phase : Site 2} {mesh : ℕ} {cut : ℤ} {height : ℕ} {upper : Bool}
    (S : InsetLiteralCapPartition P A B I R phase mesh cut height upper) :
    (Finset.univ.biUnion (fun C : ↥S.corners => (inwardCapPrism cut height (!upper) C.val).finsetCells)) =
      S.corners.biUnion (fun C => (inwardCapPrism cut height (!upper) C).finsetCells) := by
  ext u
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
  exact ⟨fun ⟨C, hu⟩ => ⟨C.val, C.property, hu⟩, fun ⟨C, hC, hu⟩ => ⟨⟨C, hC⟩, hu⟩⟩

theorem InsetLiteralCapPartition.combine_originalCaps {ι : Type} {P : Finset (Box 3)}
    (A : HalfOpenLatticeBox 3) (B : HalfOpenLatticeBox 2) (I : Finset ι) (R : ι → HalfOpenLatticeBox 3)
    (phase : Site 2) (mesh : ℕ) (lo hi : ℤ)
    (hLo : A.lower 0 ≤ lo) (hSpan : lo ≤ hi) (hHi : hi ≤ A.upper 0)
    (L : InsetLiteralCapPartition P (tailLatticeBox A) B I R phase mesh lo (phaseCapSideDepth A lo hi false) false)
    (U : InsetLiteralCapPartition P (tailLatticeBox A) B I R phase mesh hi (phaseCapSideDepth A lo hi true) true) :
    let κ := ↥L.corners ⊕ ↥U.corners
    let ordinary := L.ordinary ∪ U.ordinary
    let corner : κ → Finset (Site 3) := Sum.elim
      (fun C => (inwardCapPrism lo (phaseCapSideDepth A lo hi false) true C.val).finsetCells)
      (fun C => (inwardCapPrism hi (phaseCapSideDepth A lo hi true) false C.val).finsetCells)
    let blocked := I.biUnion (fun i => (R i).finsetCells)
    Fintype.card κ ≤ 8 ∧
    ordinary ∪ Finset.univ.biUnion corner = phaseCapCells A 0 lo hi \ blocked ∧
    Disjoint ordinary (Finset.univ.biUnion corner) ∧
    (Pairwise fun i j => Disjoint (corner i) (corner j)) ∧
    FiniteRegionTiling P ordinary := by
  intro κ ordinary corner blocked
  let Lcap := (A.axisSlab 0 (A.lower 0) lo).finsetCells
  let Ucap := (A.axisSlab 0 hi (A.upper 0)).finsetCells
  let LC := Finset.univ.biUnion (fun C : ↥L.corners =>
    (inwardCapPrism lo (phaseCapSideDepth A lo hi false) true C.val).finsetCells)
  let UC := Finset.univ.biUnion (fun C : ↥U.corners =>
    (inwardCapPrism hi (phaseCapSideDepth A lo hi true) false C.val).finsetCells)
  have hLow := L.exact_cover
  have hUp := U.exact_cover
  have hLoBox : inwardCapPrism lo (phaseCapSideDepth A lo hi false) true (tailLatticeBox A) =
      A.axisSlab 0 (A.lower 0) lo := phaseCapSide_box_eq_slab A lo hi hLo hHi false
  have hHiBox : inwardCapPrism hi (phaseCapSideDepth A lo hi true) false (tailLatticeBox A) =
      A.axisSlab 0 hi (A.upper 0) := phaseCapSide_box_eq_slab A lo hi hLo hHi true
  have hL : L.ordinary ∪ LC = Lcap \ blocked := by
    rw [show LC = _ from capPartition_corner_union L]
    simpa only [Lcap, Bool.not_false, hLoBox] using hLow
  have hU : U.ordinary ∪ UC = Ucap \ blocked := by
    rw [show UC = _ from capPartition_corner_union U]
    simpa only [Ucap, Bool.not_true, hHiBox] using hUp
  have hD : Disjoint Lcap Ucap := by
    apply Finset.disjoint_left.mpr
    intro u hl hu
    have hl := (A.mem_axisSlab_finsetCells 0 (A.lower 0) lo u).mp hl
    have hu := (A.mem_axisSlab_finsetCells 0 hi (A.upper 0) u).mp hu
    omega
  have hLC : LC ⊆ Lcap := fun u hu => Finset.sdiff_subset (hL ▸ Finset.mem_union_right L.ordinary hu)
  have hUC : UC ⊆ Ucap := fun u hu => Finset.sdiff_subset (hU ▸ Finset.mem_union_right U.ordinary hu)
  have hOL : L.ordinary ⊆ Lcap := fun u hu => Finset.sdiff_subset
    (hL ▸ Finset.mem_union_left LC hu)
  have hOU : U.ordinary ⊆ Ucap := fun u hu => Finset.sdiff_subset
    (hU ▸ Finset.mem_union_left UC hu)
  have hAll : Finset.univ.biUnion corner = LC ∪ UC := by
    ext u
    simp only [corner, LC, UC, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_union]
    constructor
    · rintro ⟨i | i, hi⟩
      · exact Or.inl ⟨i, hi⟩
      · exact Or.inr ⟨i, hi⟩
    · rintro (⟨i, hi⟩ | ⟨i, hi⟩)
      · exact ⟨.inl i, hi⟩
      · exact ⟨.inr i, hi⟩
  have hLCDis : Disjoint L.ordinary LC := by
    apply Finset.disjoint_left.mpr
    intro u ho hu
    obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hu
    exact Finset.disjoint_left.mp (L.ordinary_clear i.val i.property) ho hi
  have hUCDis : Disjoint U.ordinary UC := by
    apply Finset.disjoint_left.mpr
    intro u ho hu
    obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hu
    exact Finset.disjoint_left.mp (U.ordinary_clear i.val i.property) ho hi
  have hCard : Fintype.card κ ≤ 8 := by
    have hLCount := L.count_le
    have hUCount := U.count_le
    change Fintype.card (↥L.corners ⊕ ↥U.corners) ≤ _
    rw [Fintype.card_sum, Fintype.card_coe, Fintype.card_coe]
    omega
  refine ⟨hCard, ?_, ?_, ?_, L.ordinary_positive.union U.ordinary_positive (hD.mono hOL hOU)⟩
  · rw [hAll, show ordinary ∪ (LC ∪ UC) = (L.ordinary ∪ LC) ∪ (U.ordinary ∪ UC) by
      dsimp only [ordinary]; ac_rfl, hL, hU, ← Finset.union_sdiff_distrib]
    rfl
  · rw [hAll]
    exact Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_right.mpr ⟨hLCDis, hD.mono hOL hUC⟩,
      Finset.disjoint_union_right.mpr ⟨hD.symm.mono hOU hLC, hUCDis⟩⟩
  · intro i j hne
    apply Finset.disjoint_left.mpr
    intro u hu hv
    cases i with
    | inl i =>
      cases j with
      | inl j =>
        exact Finset.disjoint_left.mp (L.corner_pair i.property j.property (fun he => hne (congrArg Sum.inl (Subtype.ext he))))
          (((i.val.mem_finsetCells_iff _).mpr (fun k => ((HalfOpenLatticeBox.mem_finsetCells_iff _ _).mp hu) k.succ)))
          (((j.val.mem_finsetCells_iff _).mpr (fun k => ((HalfOpenLatticeBox.mem_finsetCells_iff _ _).mp hv) k.succ)))
      | inr j =>
        exact Finset.disjoint_left.mp hD
          (hLC (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hu⟩))
          (hUC (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, hv⟩))
    | inr i =>
      cases j with
      | inl j =>
        exact Finset.disjoint_left.mp hD
          (hLC (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, hv⟩))
          (hUC (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hu⟩))
      | inr j =>
        exact Finset.disjoint_left.mp (U.corner_pair i.property j.property (fun he => hne (congrArg Sum.inr (Subtype.ext he))))
          (((i.val.mem_finsetCells_iff _).mpr (fun k => ((HalfOpenLatticeBox.mem_finsetCells_iff _ _).mp hu) k.succ)))
          (((j.val.mem_finsetCells_iff _).mpr (fun k => ((HalfOpenLatticeBox.mem_finsetCells_iff _ _).mp hv) k.succ)))

end ContinuousRectangleTilings

