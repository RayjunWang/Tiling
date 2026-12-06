import Theorems.RectangleTilingsAttachForeignAnnuli
import Theorems.RectangleTilingsForeignEnclosureGeometry
import Theorems.RectangleTilingsSparseRegularEndpointCuts

/-!
# A central physical chart with arbitrarily long foreign rods

Only regular enclosure endpoints enter the coarse grid. Each raw foreign
face is retained in an independent annular chart. Actual clipped collars
prove the coarse exterior connected, and actual free enclosure faces
attach every local chart. No raw global endpoint-spacing hypothesis is used.
-/

set_option autoImplicit false
set_option maxHeartbeats 4000000
noncomputable section

namespace ContinuousRectangleTilings

open TerminalEscapes ProjectedRodExterior

private theorem removed_region_foreign_connected {V ι : Type} [Fintype V]
    (B : HalfOpenLatticeBox 3) (W : V → HalfOpenLatticeBox 3) (I : Finset ι)
    (E : ι → HalfOpenLatticeBox 3)
    (hW : RegionPathConnected LatticeUnitAdjacent
      (B.cells \ ((Finset.univ.biUnion fun v => (W v).finsetCells) : Set (Site 3))))
    (hNest : ∀ r ∈ I, (E r).IsNestedIn B) (hPos : ∀ r ∈ I, ∀ j, (E r).lower j < (E r).upper j)
    (hNonspan : ∀ r ∈ I, NonspanningTwo B (E r))
    (hPair : (I : Set ι).Pairwise fun r t => (E r).SeparatedBy (E t) 1)
    (hClear : ∀ r ∈ I, ∀ v, (E r).SeparatedBy (W v) 1) :
    RegionPathConnected LatticeUnitAdjacent
      (B.cells \ (((Finset.univ.biUnion fun v => (W v).finsetCells) : Set (Site 3)) ∪
        {u | ∃ r ∈ I, u ∈ (E r).cells})) := by
  classical
  let U := B.cells \ ((Finset.univ.biUnion fun v => (W v).finsetCells) : Set (Site 3))
  let collar (r : ι) := (collarOuter B (E r)).cells \ (E r).cells
  have hPath (r : ι) (hr : r ∈ I) : RegionPathConnected LatticeUnitAdjacent (collar r) := by
    intro u v hu hv
    apply Relation.ReflTransGen.mono ?_ (collar_connected B (E r) (hNest r hr) (hPos r hr) (hNonspan r hr) hu hv)
    rintro x z ⟨hx, hz, axis, hs, he⟩
    exact ⟨hx, hz, axis, hs.imp Eq.symm Eq.symm, he⟩
  have hSafe (r : ι) (hr : r ∈ I) : collar r ⊆ U \ {u | ∃ t ∈ I, u ∈ (E t).cells} := by
    intro u hu
    have hAmbient := (nested_collar B (E r) (hNest r hr)).2
    refine ⟨⟨fun j => ⟨(hAmbient j).1.trans (hu.1 j).1,
      (hu.1 j).2.trans_le (hAmbient j).2.2⟩, ?_⟩, ?_⟩
    · intro h
      obtain ⟨v, _, hv⟩ := Finset.mem_biUnion.mp h
      exact Set.disjoint_left.mp (clipped_collar_avoids_box B (E r) (W v) (hClear r hr v)) hu.1
        (((W v).mem_finsetCells_iff _).mp hv)
    · rintro ⟨t, ht, hut⟩
      by_cases he : r = t
      · subst t
        exact hu.2 hut
      · exact Set.disjoint_left.mp (clipped_collar_avoids_box B (E r) (E t) (hPair hr ht he)) hu.1 hut
  have hFront (r : ι) (_ : r ∈ I) {u v : Site 3}
      (hu : u ∈ U \ (E r).cells) (_ : v ∈ U) (hv : v ∈ (E r).cells)
      (hUV : LatticeUnitAdjacent u v) : u ∈ collar r := by
    refine ⟨?_, hu.2⟩
    obtain ⟨axis, hs, he⟩ := hUV
    intro j
    have hj := hv j
    have hStep : (E r).lower j - 1 ≤ u j ∧ u j < (E r).upper j + 1 := by
      by_cases h : j = axis
      · subst j
        rcases hs with hs | hs <;> omega
      · rw [he j h]
        omega
    exact ⟨max_le (hu.1.1 j).1 hStep.1, lt_min (hu.1.1 j).2 hStep.2⟩
  have hp := regionPathConnected_remove_nodes_with_collars
    (fun u v ⟨j, hs, he⟩ => ⟨j, hs.symm, fun k hk => (he k hk).symm⟩)
    I (fun r => (E r).cells) collar hW hPath
    (fun r hr => collar_nonempty B (E r) (hNest r hr) (hPos r hr) (hNonspan r hr)) hSafe hFront
  have hEq : U \ {u | ∃ r ∈ I, u ∈ (E r).cells} =
      B.cells \ (((Finset.univ.biUnion fun v => (W v).finsetCells) : Set (Site 3)) ∪
        {u | ∃ r ∈ I, u ∈ (E r).cells}) := by ext u; simp only [U, Set.mem_diff, Set.mem_union]; tauto
  rwa [hEq] at hp

private theorem protected_face_neighbor_mem {V ι : Type} [Fintype V]
    (B : HalfOpenLatticeBox 3) (W : V → HalfOpenLatticeBox 3) (I : Finset ι)
    (E : ι → HalfOpenLatticeBox 3) (r : ι) (hr : r ∈ I) (axis : Fin 3) (reflected : Bool)
    (hNest : (E r).IsNestedIn B) (hPos : ∀ j, (E r).lower j < (E r).upper j)
    (hFace : if reflected then B.lower axis < (E r).lower axis else (E r).upper axis < B.upper axis)
    (hPair : ∀ t ∈ I, t ≠ r → (E r).SeparatedBy (E t) 1)
    (hClear : ∀ v, (E r).SeparatedBy (W v) 1) :
    enclosureFaceNeighborSite (E r) axis reflected ∈ B.finsetCells \
      ((Finset.univ.biUnion fun v => (W v).finsetCells) ∪ I.biUnion fun r => (E r).finsetCells) := by
  classical
  have hs := enclosureFaceNeighborSite_mem_exterior B I E r hr (E r) rfl axis reflected hNest hPos hFace hPair
  obtain ⟨hB, hNo⟩ := Finset.mem_sdiff.mp hs
  refine Finset.mem_sdiff.mpr ⟨hB, ?_⟩
  intro hu
  rcases Finset.mem_union.mp hu with hu | hu
  · obtain ⟨v, _, hv⟩ := Finset.mem_biUnion.mp hu
    exact enclosureFaceNeighborSite_avoids (E r) (W v) axis reflected hPos (hClear v) hv
  · exact hNo hu

/-- One fat chart covers the exact projected central domain outside W
and the actual foreign rectangles. No upper side-length bound is imposed
on a foreign carrier. The only endpoint-grid condition concerns the
already constructed W cells; all foreign endpoints are handled locally. -/
theorem exists_centralForeignChart_with_collars {V ι : Type} [Fintype V]
    (fat C : ℕ) (hFat : 0 < fat) (hC : 0 < C) (hWide : 27 * fat < C)
    (B : HalfOpenLatticeBox 3) (W : V → HalfOpenLatticeBox 3) (I : Finset ι)
    (R : ι → HalfOpenLatticeBox 3)
    (hB : ∀ j, (C : ℤ) ≤ B.upper j - B.lower j)
    (hWEndpoints : ∀ v, HasRegularEndpoints B C (W v))
    (hWConnected : RegionPathConnected LatticeUnitAdjacent
      (B.cells \ ((Finset.univ.biUnion fun v => (W v).finsetCells) : Set (Site 3))))
    (hWNonempty : (B.finsetCells \ Finset.univ.biUnion (fun v => (W v).finsetCells)).Nonempty)
    (hNest : ∀ r ∈ I, (R r).IsNestedIn B)
    (hInner : ∀ r ∈ I, ∀ j, (C : ℤ) ≤ (R r).upper j - (R r).lower j)
    (hNonspan : ∀ r ∈ I, NonspanningTwo B (R r))
    (hLower : ∀ r ∈ I, ∀ j, (R r).lower j = B.lower j ∨ 4 * (C : ℤ) ≤ (R r).lower j - B.lower j)
    (hUpper : ∀ r ∈ I, ∀ j, (R r).upper j = B.upper j ∨ 4 * (C : ℤ) ≤ B.upper j - (R r).upper j)
    (hPair : (I : Set ι).Pairwise fun r t => (R r).SeparatedBy (R t) (6 * (C : ℤ) + 1))
    (hClear : ∀ r ∈ I, ∀ v, (R r).SeparatedBy (W v) (3 * (C : ℤ) + 1)) :
    ∃ A : ExteriorFatChart fat (B.finsetCells \
      ((Finset.univ.biUnion fun v => (W v).finsetCells) ∪ I.biUnion fun r => (R r).finsetCells)),
      A.count ≤ ((2 * (Fintype.card V + I.card) + 2) * (2 * (Fintype.card V + I.card) + 2)) ^ 3 + 27 * I.card ∧
      ∃ E : ι → HalfOpenLatticeBox 3, (∀ r ∈ I, (R r).IsNestedIn (E r)) ∧
        ((I : Set ι).Pairwise fun r t => (E r).SeparatedBy (E t) 1) ∧
        (∀ r ∈ I, ∀ j,
          (B.lower j < (R r).lower j → (C : ℤ) ≤ (R r).lower j - (E r).lower j) ∧
          ((R r).upper j < B.upper j → (C : ℤ) ≤ (E r).upper j - (R r).upper j)) ∧
        ∀ r ∈ I, ∀ c, AnnularGridValid (E r) (R r) c →
          ∃ v, A.cell v = annularGridCell (E r) (R r) c := by
  classical
  have hC' : (0 : ℤ) < C := Int.natCast_pos.mpr hC
  have hFine : fat ≤ C := by omega
  obtain ⟨lo, hi, hlo, hhi, hRNest, hPadLower, hPadUpper, hContactLower, hContactUpper⟩ :=
    exists_boundaryControlledRegularEnclosures hC B I R hB hNest
      (fun r hr j => (hLower r hr j).imp id (fun h => by omega))
      (fun r hr j => (hUpper r hr j).imp id (fun h => by omega))
  let E (r : ι) := regularBoxEnclosure B C (lo r) (hi r)
  have hBounds (r : ι) (hr : r ∈ I) (j : Fin 3) :
      (E r).upper j - (R r).upper j ≤ 3 * (C : ℤ) ∧ (R r).lower j - (E r).lower j ≤ 3 * (C : ℤ) :=
    ⟨(hPadUpper r hr j).2, (hPadLower r hr j).2⟩
  have hENest (r : ι) (hr : r ∈ I) : (E r).IsNestedIn B := by
    apply regularBoxEnclosure_nested_of_ordered hC B (lo r) (hi r) hB (hlo r) (hhi r)
    intro j
    have hn := hRNest r hr j
    change (E r).lower j ≤ (R r).lower j ∧ (R r).lower j ≤ (R r).upper j ∧ (R r).upper j ≤ (E r).upper j at hn
    change (E r).lower j ≤ (E r).upper j
    omega
  have hEPos (r : ι) (hr : r ∈ I) (j : Fin 3) : (E r).lower j < (E r).upper j := by
    have hn := hRNest r hr j
    change (E r).lower j ≤ (R r).lower j ∧ (R r).lower j ≤ (R r).upper j ∧ (R r).upper j ≤ (E r).upper j at hn
    have hi := hInner r hr j
    omega
  have hNS (r : ι) (hr : r ∈ I) : NonspanningTwo B (E r) ∧ NonspanningTwo (E r) (R r) :=
    controlled_enclosure_nonspanning_two B (R r) (E r) C hC' (hBounds r hr)
      (hLower r hr) (hUpper r hr) (hContactLower r hr) (hContactUpper r hr) (hNonspan r hr)
  have hFace (r : ι) (hr : r ∈ I) : ∃ axis : Fin 3, ∃ reflected : Bool, if reflected then
      B.lower axis < (E r).lower axis ∧ (E r).lower axis < (R r).lower axis else
      (R r).upper axis < (E r).upper axis ∧ (E r).upper axis < B.upper axis :=
    controlled_enclosure_free_face B (R r) (E r) C hC' (hBounds r hr)
      (hLower r hr) (hUpper r hr) (hContactLower r hr) (hContactUpper r hr) (hNonspan r hr)
  have hEPair : (I : Set ι).Pairwise fun r t => (E r).SeparatedBy (E t) 1 := by
    intro r hr t ht hrt
    exact controlled_enclosures_separated (R r) (R t) (E r) (E t) C 1 (hBounds r hr) (hBounds t ht) (hPair hr ht hrt)
  have hEClear (r : ι) (hr : r ∈ I) (v : V) : (E r).SeparatedBy (W v) 1 :=
    controlled_enclosure_avoids (R r) (E r) (W v) C 1 (hBounds r hr) (hClear r hr v)
  let wholeW := Finset.univ.biUnion fun v => (W v).finsetCells
  let U := B.finsetCells \ (wholeW ∪ I.biUnion fun r => (E r).finsetCells)
  have hUNonempty : U.Nonempty := by
    by_cases he : I = ∅
    · simpa only [U, he, Finset.biUnion_empty, Finset.union_empty] using hWNonempty
    · obtain ⟨r, hr⟩ := Finset.nonempty_iff_ne_empty.mpr he
      obtain ⟨axis, reflected, hF⟩ := hFace r hr
      have hOuterFace : if reflected then B.lower axis < (E r).lower axis else (E r).upper axis < B.upper axis := by
        cases reflected
        · exact hF.2
        · exact hF.1
      exact ⟨_, protected_face_neighbor_mem B W I E r hr axis reflected (hENest r hr) (hEPos r hr) hOuterFace
        (fun t ht htr => hEPair hr ht (Ne.symm htr)) (hEClear r hr)⟩
  let J : Finset (V ⊕ ι) := Finset.univ.disjSum I
  let obstacle : V ⊕ ι → HalfOpenLatticeBox 3 := Sum.elim W E
  have hCount : J.card ≤ Fintype.card V + I.card := by simp only [J, Finset.card_disjSum, Finset.card_univ, le_refl]
  have hRegular (r : V ⊕ ι) (hr : r ∈ J) : HasRegularEndpoints B C (obstacle r) := by
    cases r with
    | inl v => exact hWEndpoints v
    | inr r => exact regularBoxEnclosure_hasRegularEndpoints B C (lo r) (hi r) (hlo r) (hhi r)
  obtain ⟨levels, hLevelsCount, hAmbientEnds, hObstacleEnds, hSpacing⟩ :=
    exists_sparseRegularEndpointCuts hC B J obstacle (Fintype.card V + I.card) hCount hB hRegular
  have hObstacles : J.biUnion (fun r => (obstacle r).finsetCells) = wholeW ∪ I.biUnion (fun r => (E r).finsetCells) := by
    ext u
    constructor
    · intro hu
      obtain ⟨r, hr, hu⟩ := Finset.mem_biUnion.mp hu
      cases r with
      | inl v => exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨v, Finset.mem_univ _, hu⟩)
      | inr r => exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨r, Finset.inr_mem_disjSum.mp hr, hu⟩)
    · intro hu
      rcases Finset.mem_union.mp hu with hu | hu
      · obtain ⟨v, hv, hu⟩ := Finset.mem_biUnion.mp hu
        exact Finset.mem_biUnion.mpr ⟨.inl v, Finset.inl_mem_disjSum.mpr hv, hu⟩
      · obtain ⟨r, hr, hu⟩ := Finset.mem_biUnion.mp hu
        exact Finset.mem_biUnion.mpr ⟨.inr r, Finset.inr_mem_disjSum.mpr hr, hu⟩
  have hEq : cohortCommonExterior B J obstacle = U := by unfold cohortCommonExterior; rw [hObstacles]
  have hSet : (U : Set (Site 3)) = B.cells \ ((wholeW : Set (Site 3)) ∪ {u | ∃ r ∈ I, u ∈ (E r).cells}) := by
    ext u
    simp only [U, Finset.mem_coe, Finset.mem_sdiff, Finset.mem_union, Finset.mem_biUnion,
      HalfOpenLatticeBox.mem_finsetCells_iff, Set.mem_diff, Set.mem_union, Set.mem_setOf_eq]
  have hConnected : RegionPathConnected WireGridAdjacent (cohortCommonExterior B J obstacle : Set (Site 3)) := by
    rw [hEq, hSet]
    intro u v hu hv
    have hp := removed_region_foreign_connected B W I E hWConnected hENest hEPos (fun r hr => (hNS r hr).1)
      hEPair hEClear hu hv
    apply Relation.ReflTransGen.mono ?_ hp
    rintro x z ⟨hx, hz, axis, hs, he⟩
    exact ⟨hx, hz, axis, hs.imp Eq.symm Eq.symm, he⟩
  obtain ⟨n, cells, root, hn, hCover, hDisj, hWidth, hGrid, hPath⟩ :=
    exists_fatCohortCommonExterior_grid_with_grid levels B J obstacle (2 * (Fintype.card V + I.card) + 2) C
      hLevelsCount hAmbientEnds hObstacleEnds hSpacing hConnected (hEq.symm ▸ hUNonempty)
  let background : ExteriorFatChart C U := ⟨n, cells, root, hCover.trans hEq, hDisj, hWidth, hPath⟩
  obtain ⟨A, hACount, hCells⟩ := exists_attachForeignAnnuli_with_cells fat hFat C (Int.ofNat_lt.mpr hWide) B W I E R levels
    background hGrid (fun r hr => hObstacleEnds (.inr r) (Finset.inr_mem_disjSum.mpr hr)) hENest hRNest
    (fun r hr j => (Int.ofNat_le.mpr hFine).trans (hInner r hr j))
    (fun r hr j => (hPadLower r hr j).1.imp id (fun h => (Int.ofNat_le.mpr hFine).trans h))
    (fun r hr j => (hPadUpper r hr j).1.imp id (fun h => (Int.ofNat_le.mpr hFine).trans h))
    (fun r hr => (hNS r hr).2) hEPair hEClear hFace
  refine ⟨A, hACount.trans (Nat.add_le_add_right hn _), E, hRNest, hEPair, ?_, hCells⟩
  intro r hr j
  constructor
  · intro h
    exact (hContactLower r hr j).resolve_left h.ne'
  · intro h
    exact (hContactUpper r hr j).resolve_left h.ne

theorem exists_centralForeignChart {V ι : Type} [Fintype V]
    (fat C : ℕ) (hFat : 0 < fat) (hC : 0 < C) (hWide : 27 * fat < C)
    (B : HalfOpenLatticeBox 3) (W : V → HalfOpenLatticeBox 3) (I : Finset ι)
    (R : ι → HalfOpenLatticeBox 3)
    (hB : ∀ j, (C : ℤ) ≤ B.upper j - B.lower j)
    (hWEndpoints : ∀ v, HasRegularEndpoints B C (W v))
    (hWConnected : RegionPathConnected LatticeUnitAdjacent
      (B.cells \ ((Finset.univ.biUnion fun v => (W v).finsetCells) : Set (Site 3))))
    (hWNonempty : (B.finsetCells \ Finset.univ.biUnion (fun v => (W v).finsetCells)).Nonempty)
    (hNest : ∀ r ∈ I, (R r).IsNestedIn B)
    (hInner : ∀ r ∈ I, ∀ j, (C : ℤ) ≤ (R r).upper j - (R r).lower j)
    (hNonspan : ∀ r ∈ I, NonspanningTwo B (R r))
    (hLower : ∀ r ∈ I, ∀ j, (R r).lower j = B.lower j ∨ 4 * (C : ℤ) ≤ (R r).lower j - B.lower j)
    (hUpper : ∀ r ∈ I, ∀ j, (R r).upper j = B.upper j ∨ 4 * (C : ℤ) ≤ B.upper j - (R r).upper j)
    (hPair : (I : Set ι).Pairwise fun r t => (R r).SeparatedBy (R t) (6 * (C : ℤ) + 1))
    (hClear : ∀ r ∈ I, ∀ v, (R r).SeparatedBy (W v) (3 * (C : ℤ) + 1)) :
    ∃ A : ExteriorFatChart fat (B.finsetCells \
      ((Finset.univ.biUnion fun v => (W v).finsetCells) ∪ I.biUnion fun r => (R r).finsetCells)),
      A.count ≤ ((2 * (Fintype.card V + I.card) + 2) * (2 * (Fintype.card V + I.card) + 2)) ^ 3 + 27 * I.card := by
  obtain ⟨A, hCount, _⟩ := exists_centralForeignChart_with_collars fat C hFat hC hWide B W I R
    hB hWEndpoints hWConnected hWNonempty hNest hInner hNonspan hLower hUpper hPair hClear
  exact ⟨A, hCount⟩

end ContinuousRectangleTilings
