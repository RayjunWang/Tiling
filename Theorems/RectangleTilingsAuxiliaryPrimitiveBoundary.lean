import Theorems.RectangleTilingsUniformFatOuterCapCover
import Theorems.RectangleTilingsFatPartitionGaps

/-! Read exact boundary margins from the full actual fat partition. -/

set_option autoImplicit false
set_option maxHeartbeats 2400000
noncomputable section

namespace ContinuousRectangleTilings

theorem HalfOpenLatticeBox.isNestedIn_of_positive_cells_subset {d : ℕ}
    {D B : HalfOpenLatticeBox d} (hD : ∀ j, D.lower j < D.upper j)
    (hSub : D.finsetCells ⊆ B.finsetCells) : D.IsNestedIn B := by
  have hl : D.lower ∈ D.finsetCells := (D.mem_finsetCells_iff _).mpr (fun j => ⟨le_rfl, hD j⟩)
  have hu : (fun j => D.upper j - 1) ∈ D.finsetCells := by
    apply (D.mem_finsetCells_iff _).mpr
    intro j
    have h := hD j
    change D.lower j ≤ D.upper j - 1 ∧ D.upper j - 1 < D.upper j
    constructor <;> omega
  intro j
  have hlo := ((B.mem_finsetCells_iff _).mp (hSub hl) j).1
  have hhi := ((B.mem_finsetCells_iff _).mp (hSub hu) j).2
  change D.upper j - 1 < B.upper j at hhi
  exact ⟨hlo, (hD j).le, by omega⟩

theorem projectedLatticeBox_cells_subset_of_extruded {D : HalfOpenLatticeBox 4}
    (movie : Fin 4) (start : ℤ) (height : ℕ) (U : Finset (Site 3))
    (hD : D.lower movie < D.upper movie)
    (hSub : D.finsetCells ⊆ extrudedRegion movie start height U) :
    (projectedLatticeBox D movie).finsetCells ⊆ U := by
  intro v hv
  let u : Site 4 := Fin.insertNth movie (D.lower movie) v
  have hu : u ∈ D.finsetCells := by
    apply (D.mem_finsetCells_iff _).mpr
    intro j
    obtain he | ⟨k, rfl⟩ := Fin.eq_self_or_eq_succAbove movie j
    · subst j
      simpa only [u, Fin.insertNth_apply_same] using And.intro (le_refl (D.lower movie)) hD
    · simpa only [u, Fin.insertNth_apply_succAbove] using
        ((projectedLatticeBox D movie).mem_finsetCells_iff v).mp hv k
  simpa only [u, Fin.removeNth_insertNth] using ((mem_extrudedRegion _ _ _ _ _).mp (hSub hu)).2.2

/-- A whole auxiliary primitive abuts an outside face or has an entire
minimum-width partition cell between its face and that boundary. -/
theorem AuxiliaryBasePrimitiveCover.boundaryGaps_of_fatComplement {ι : Type*}
    (B : HalfOpenLatticeBox 3) (I : Finset ι) (H : ι → HalfOpenLatticeBox 3)
    (M width bound : ℕ) (gap : ℤ) (hGap : 0 < gap)
    (hNest : ∀ p ∈ I, (H p).IsNestedIn B)
    (hWide : ∀ p ∈ I, ∀ j, gap ≤ (H p).upper j - (H p).lower j)
    (hApart : (I : Set ι).PairwiseDisjoint (fun p => (H p).finsetCells))
    (C : AuxiliaryBasePrimitiveCover M width bound (B.finsetCells \ I.biUnion fun p => (H p).finsetCells))
    (hFat : ∀ p j, gap ≤ (C.box p).upper j - (C.box p).lower j)
    (p : Fin C.count) (j : Fin 3) :
    ((C.box p).lower j = B.lower j ∨ gap ≤ (C.box p).lower j - B.lower j) ∧
      ((C.box p).upper j = B.upper j ∨ gap ≤ B.upper j - (C.box p).upper j) := by
  classical
  let J := I.disjSum (Finset.univ : Finset (Fin C.count))
  let F : ι ⊕ Fin C.count → HalfOpenLatticeBox 3 := Sum.elim H C.box
  let holes := I.biUnion fun p => (H p).finsetCells
  have hHoleSub : holes ⊆ B.finsetCells :=
    Finset.biUnion_subset.mpr (fun p hp => (hNest p hp).finsetCells_subset)
  have hCSub (p : Fin C.count) : (C.box p).finsetCells ⊆ B.finsetCells \ holes := by
    calc
      _ ⊆ Finset.univ.biUnion (fun q => (C.box q).finsetCells) := Finset.subset_biUnion_of_mem _ (Finset.mem_univ p)
      _ = _ := C.cover
  have hN (p : ι ⊕ Fin C.count) (hp : p ∈ J) : (F p).IsNestedIn B := by
    cases p with
    | inl p => exact hNest p (Finset.inl_mem_disjSum.mp hp)
    | inr p =>
      exact HalfOpenLatticeBox.isNestedIn_of_positive_cells_subset
        (fun j => sub_pos.mp (hGap.trans_le (hFat p j))) ((hCSub p).trans Finset.sdiff_subset)
  have hW (p : ι ⊕ Fin C.count) (hp : p ∈ J) (j : Fin 3) : gap ≤ (F p).upper j - (F p).lower j := by
    cases p with
    | inl p => exact hWide p (Finset.inl_mem_disjSum.mp hp) j
    | inr p => exact hFat p j
  have hCross (p : ι) (hp : p ∈ I) (q : Fin C.count) :
      Disjoint (H p).finsetCells (C.box q).finsetCells := by
    have hd : Disjoint holes (B.finsetCells \ holes) := Finset.sdiff_disjoint.symm
    exact hd.mono (Finset.subset_biUnion_of_mem (fun p => (H p).finsetCells) hp) (hCSub q)
  have hD : (J : Set (ι ⊕ Fin C.count)).PairwiseDisjoint (fun p => (F p).finsetCells) := by
    intro p hp q hq hne
    cases p with
    | inl p =>
      have hp' := Finset.inl_mem_disjSum.mp hp
      cases q with
      | inl q => exact hApart hp' (Finset.inl_mem_disjSum.mp hq) (fun h => hne (congrArg Sum.inl h))
      | inr q => exact hCross p hp' q
    | inr p =>
      cases q with
      | inl q => exact (hCross q (Finset.inl_mem_disjSum.mp hq) p).symm
      | inr q => exact C.disjoint (fun h => hne (congrArg Sum.inr h))
  have hAll : J.biUnion (fun p => (F p).finsetCells) =
      holes ∪ (Finset.univ : Finset (Fin C.count)).biUnion (fun p => (C.box p).finsetCells) := by
    ext u
    simp only [J, holes, Finset.mem_biUnion, Finset.mem_disjSum, Finset.mem_union, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨p, (⟨q, hq, rfl⟩ | ⟨q, rfl⟩), h⟩
      · exact Or.inl ⟨q, hq, h⟩
      · exact Or.inr ⟨q, h⟩
    · rintro (⟨q, hq, hu⟩ | ⟨q, hu⟩)
      · exact ⟨Sum.inl q, Or.inl ⟨q, hq, rfl⟩, hu⟩
      · exact ⟨Sum.inr q, Or.inr ⟨q, rfl⟩, hu⟩
  have hCover : J.biUnion (fun p => (F p).finsetCells) = B.finsetCells := by
    rw [hAll, C.cover, Finset.union_comm]
    exact Finset.sdiff_union_of_subset hHoleSub
  exact B.boundaryGaps_of_fat_partition J F gap hGap hW hN hD hCover (.inr p)
    (Finset.inr_mem_disjSum.mpr (Finset.mem_univ p)) j

end ContinuousRectangleTilings
