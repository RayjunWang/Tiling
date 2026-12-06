import Theorems.RectangleTilingsAuxiliaryPrimitiveBoundary

/-! Transfer outer boundary padding through the partition by exclusions,
actual array footprints and auxiliary cap boxes. -/

set_option autoImplicit false
set_option maxHeartbeats 2300000

noncomputable section

namespace ContinuousRectangleTilings

theorem AuxiliaryBasePrimitiveCover.boundaryGaps_of_inventoryComplement {ι κ : Type*}
    (B : HalfOpenLatticeBox 3) (I : Finset ι) (J : Finset κ) (E : ι → HalfOpenLatticeBox 3)
    (H : κ → HalfOpenLatticeBox 3) (M width bound : ℕ) (pad : ℤ) (hPad : 0 < pad)
    (hENest : ∀ p ∈ I, (E p).IsNestedIn B)
    (hHNest : ∀ p ∈ J, (H p).IsNestedIn B)
    (hEW : ∀ p ∈ I, ∀ j, pad ≤ (E p).upper j - (E p).lower j)
    (hHW : ∀ p ∈ J, ∀ j, pad ≤ (H p).upper j - (H p).lower j)
    (hESep : (I : Set ι).PairwiseDisjoint fun p => (E p).finsetCells)
    (hHSep : (J : Set κ).PairwiseDisjoint fun p => (H p).finsetCells)
    (hApart : ∀ p ∈ I, ∀ q ∈ J, Disjoint (E p).finsetCells (H q).finsetCells)
    (C : AuxiliaryBasePrimitiveCover M width bound
      ((B.finsetCells \ I.biUnion (fun p => (E p).finsetCells)) \ J.biUnion (fun p => (H p).finsetCells)))
    (hCW : ∀ p j, pad ≤ (C.box p).upper j - (C.box p).lower j)
    (p : Fin C.count) (j : Fin 3) :
    ((C.box p).lower j = B.lower j ∨ pad ≤ (C.box p).lower j - B.lower j) ∧
      ((C.box p).upper j = B.upper j ∨ pad ≤ B.upper j - (C.box p).upper j) := by
  classical
  let K := I.disjSum J
  let F := Sum.elim E H
  have hNest (q : ι ⊕ κ) (hq : q ∈ K) : (F q).IsNestedIn B := by
    cases q with
    | inl q => exact hENest q (Finset.inl_mem_disjSum.mp hq)
    | inr q => exact hHNest q (Finset.inr_mem_disjSum.mp hq)
  have hWidth (q : ι ⊕ κ) (hq : q ∈ K) (j : Fin 3) : pad ≤ (F q).upper j - (F q).lower j := by
    cases q with
    | inl q => exact hEW q (Finset.inl_mem_disjSum.mp hq) j
    | inr q => exact hHW q (Finset.inr_mem_disjSum.mp hq) j
  have hPair : (K : Set (ι ⊕ κ)).PairwiseDisjoint fun p => (F p).finsetCells := by
    intro x hx y hy hne
    cases x with
    | inl x =>
      cases y with
      | inl y =>
          exact hESep (Finset.inl_mem_disjSum.mp hx) (Finset.inl_mem_disjSum.mp hy)
            (fun he => hne (congrArg Sum.inl he))
      | inr y => exact hApart x (Finset.inl_mem_disjSum.mp hx) y (Finset.inr_mem_disjSum.mp hy)
    | inr x =>
      cases y with
      | inl y => exact (hApart y (Finset.inl_mem_disjSum.mp hy) x (Finset.inr_mem_disjSum.mp hx)).symm
      | inr y =>
          exact hHSep (Finset.inr_mem_disjSum.mp hx) (Finset.inr_mem_disjSum.mp hy)
            (fun he => hne (congrArg Sum.inr he))
  have hUnion : K.biUnion (fun p => (F p).finsetCells) =
      I.biUnion (fun p => (E p).finsetCells) ∪ J.biUnion (fun p => (H p).finsetCells) := by
    ext u
    simp only [K, Finset.mem_biUnion, Finset.mem_disjSum, Finset.mem_union]
    constructor
    · rintro ⟨q, (⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩), hu⟩
      · exact Or.inl ⟨a, ha, hu⟩
      · exact Or.inr ⟨a, ha, hu⟩
    · rintro (⟨a, ha, hu⟩ | ⟨a, ha, hu⟩)
      · exact ⟨Sum.inl a, Or.inl ⟨a, ha, rfl⟩, hu⟩
      · exact ⟨Sum.inr a, Or.inr ⟨a, ha, rfl⟩, hu⟩
  have hRead : (B.finsetCells \ I.biUnion (fun p => (E p).finsetCells)) \ J.biUnion (fun p => (H p).finsetCells) =
      B.finsetCells \ K.biUnion (fun p => (F p).finsetCells) := by
    rw [hUnion]
    ext u
    simp only [Finset.mem_sdiff, Finset.mem_union]
    tauto
  exact (C.castRegion hRead).boundaryGaps_of_fatComplement B K F M width bound pad hPad
    hNest hWidth hPair hCW p j

end ContinuousRectangleTilings

