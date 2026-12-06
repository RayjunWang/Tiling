import Theorems.RectangleTilingsNativeCoreDeliveryChart

/-! A wide marked free corner may avoid the obstacles along any coordinate.
This lets a thin cap use a lateral free side while emitting normally. -/

set_option autoImplicit false
set_option maxHeartbeats 4600000
noncomputable section

namespace ContinuousRectangleTilings

theorem exists_wideMarkedExteriorGrid_free_axis {I : Type} [Fintype I]
    (A : HalfOpenLatticeBox 3) (box : I → HalfOpenLatticeBox 3) (s : Fin 3 → Bool) (freeAxis : Fin 3)
    (fat : ℕ) (room : Fin 3 → ℕ) (hFat : 0 < fat) (K : ℕ) (hCount : Fintype.card I ≤ K) :
    let levels := bentTrackChartLevels A box
    let U := cohortCommonExterior A Finset.univ box
    (∀ j x y, x ∈ levels j → y ∈ levels j → x < y → (fat : ℤ) ≤ y - x) →
    (∀ j x, x ∈ levels j →
      if s j then A.lower j < x → (room j : ℤ) ≤ x - A.lower j
      else x < A.upper j → (room j : ℤ) ≤ A.upper j - x) →
    (∀ t, if s freeAxis then A.lower freeAxis < (box t).lower freeAxis else (box t).upper freeAxis < A.upper freeAxis) →
    (∀ j, A.lower j < A.upper j) →
    RegionPathConnected WireGridAdjacent (U : Set (Site 3)) →
    ∃ C : ExteriorFatChart fat U, C.count ≤ ((2 + 2 * K) * (2 + 2 * K)) ^ 3 ∧
      (∀ t, (C.cell t).IsGridCell levels) ∧
      ∃ v : Fin C.count, (C.cell v).IsNestedIn A ∧
        (∀ j, if s j then (C.cell v).lower j = A.lower j else (C.cell v).upper j = A.upper j) ∧
        (∀ j, (room j : ℤ) ≤ (C.cell v).upper j - (C.cell v).lower j) := by
  classical
  intro levels U hGap hRoom hBefore hAPos hConn
  have hN (j : Fin 3) : (levels j).card ≤ 2 + 2 * K := by
    have h := bentTrackChartLevels_card A box j
    change (levels j).card ≤ _ at h
    omega
  have hLevels (j : Fin 3) : A.lower j ∈ levels j ∧ A.upper j ∈ levels j := by
    simp [levels, bentTrackChartLevels]
  have hObs (t : I) (_ : t ∈ Finset.univ) (j : Fin 3) :
      (box t).lower j ∈ levels j ∧ (box t).upper j ∈ levels j := by
    have hl : (box t).lower j ∈ Finset.univ.biUnion (fun k => {(box k).lower j, (box k).upper j}) :=
      Finset.mem_biUnion.mpr ⟨t, Finset.mem_univ _, Finset.mem_insert_self _ _⟩
    have hu : (box t).upper j ∈ Finset.univ.biUnion (fun k => {(box k).lower j, (box k).upper j}) :=
      Finset.mem_biUnion.mpr ⟨t, Finset.mem_univ _, Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩
    exact ⟨Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hl),
      Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hu)⟩
  let x := reflectedFarCorner A s
  have hx : x ∈ U := by
    refine Finset.mem_sdiff.mpr ⟨(A.mem_finsetCells_iff x).mpr ?_, ?_⟩
    · intro j
      have hj := hAPos j
      cases hs : s j <;> simp [x, reflectedFarCorner, hs] <;> omega
    · intro hOut
      obtain ⟨t, _, ht⟩ := Finset.mem_biUnion.mp hOut
      have ht₀ := ((box t).mem_finsetCells_iff x).mp ht freeAxis
      have hB := hBefore t
      cases hs : s freeAxis <;> simp [x, reflectedFarCorner, hs] at ht₀ hB <;> omega
  obtain ⟨n, cell, root, hBound, hCover, hDisj, hWidths, hGrid, hPaths⟩ :=
    exists_fatCohortCommonExterior_grid_with_grid levels A Finset.univ box (2 + 2 * K) fat
      hN hLevels hObs hGap hConn ⟨x, hx⟩
  let C : ExteriorFatChart fat U := ⟨n, cell, root, hCover, hDisj, hWidths, hPaths⟩
  have hx' : x ∈ (Finset.univ.biUnion fun v => (cell v).finsetCells) := hCover.symm ▸ hx
  obtain ⟨v, _, hv⟩ := Finset.mem_biUnion.mp hx'
  have hPos (j : Fin 3) : (cell v).lower j < (cell v).upper j := by
    have hw := hWidths v j
    have hf := Int.natCast_pos.mpr hFat
    omega
  have hBounds := HalfOpenLatticeBox.endpoint_bounds_of_finset_subset hPos
    ((C.cell_subset v).trans (show U ⊆ A.finsetCells from Finset.sdiff_subset))
  have hEdge (j : Fin 3) : if s j then (cell v).lower j = A.lower j else (cell v).upper j = A.upper j := by
    have h := ((cell v).mem_finsetCells_iff x).mp hv j
    obtain ⟨hl, hu⟩ := hBounds j
    cases hs : s j <;> simp [x, reflectedFarCorner, hs] at h ⊢ <;> omega
  refine ⟨C, hBound, hGrid, v, fun j => ⟨(hBounds j).1, (hPos j).le, (hBounds j).2⟩, hEdge, ?_⟩
  intro j
  have he := hEdge j
  have hg := hGrid v j
  have hp := hPos j
  cases hs : s j
  · simp only [hs, Bool.false_eq_true, if_false] at he
    have h := hRoom j ((cell v).lower j) hg.1
    simp only [hs, Bool.false_eq_true, if_false] at h
    change (room j : ℤ) ≤ (cell v).upper j - (cell v).lower j
    exact he.symm ▸ h (he ▸ hp)
  · simp only [hs, if_true] at he
    have h := hRoom j ((cell v).upper j) hg.2.1
    simp only [hs, if_true] at h
    change (room j : ℤ) ≤ (cell v).upper j - (cell v).lower j
    exact he.symm ▸ h (he ▸ hp)


end ContinuousRectangleTilings

