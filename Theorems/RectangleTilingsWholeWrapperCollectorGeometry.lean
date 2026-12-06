import Theorems.RectangleTilingsWholeWrapperAmbient

/-! The geometric and charge inputs of the phase collector, from selected whole rooms. -/

set_option autoImplicit false
set_option maxHeartbeats 3000000
noncomputable section

namespace ContinuousRectangleTilings

variable {κ ι : Type} [Fintype κ]
  {mesh : ℕ+} {bound capDepth normalPeriod : ℕ} {ambient : HalfOpenLatticeBox 3}
  {physical room : κ → HalfOpenLatticeBox 3} {lo hi phase : ℤ}
  (G : RawWholeFingerGeometry mesh bound capDepth ambient physical room lo hi phase normalPeriod)
  {J : Finset ι} {R : ι → HalfOpenLatticeBox 3} {normal : ι → Fin 3} {own : κ → ι}
  {N K gap margin length : ℕ} {q : κ → Site 2} {y : κ → ℤ} {level spineY : ℤ}
  (S : PrivateWrapper.SelectedPlacement J (nativeRoomBase room) R normal own
    (nativeRoomStart room) (nativeRoomHeight room) (RodPrivateColumns.transverse ambient) lo hi phase
    N K mesh (wholeFingerWidth bound mesh capDepth) mesh gap margin length q y level spineY)

include G S

theorem RawWholeFingerGeometry.selected_wrapper_geometry
    (hLo : ambient.lower 0 ≤ lo) (hHi : hi ≤ ambient.upper 0)
    (hLength : (mesh : ℕ) ≤ length) (hGap : (mesh : ℕ) ≤ gap)
    {P : Finset (Box 3)} (hP : TwoAxisCondition P)
    (hPeriod : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ normalPeriod)
    (hPeriodMesh : normalPeriod ∣ (mesh : ℕ)) :
    let arena := PrivateWrapper.arena mesh (nativeRoomBase room) q y (nativeRoomStart room)
      (nativeRoomHeight room) level length (PrivateWrapper.leftEdge (RodPrivateColumns.transverse ambient) margin)
      (PrivateWrapper.rightEdge (RodPrivateColumns.transverse ambient) margin) spineY
    let middle := arena.filter (fun u => lo ≤ u 0 ∧ u 0 < hi)
    arena ⊆ ambient.finsetCells ∧
      middle ⊆ (ambient.axisSlab 0 lo hi).finsetCells ∧
      Disjoint (phaseCapCells ambient 0 lo hi) middle ∧
      phaseCapCells ambient 0 lo hi ∪ middle = phaseCapCells ambient 0 lo hi ∪ arena ∧
      Finset.univ.biUnion (fun i => (physical i).finsetCells) ⊆ phaseCapCells ambient 0 lo hi ∪ middle ∧
      finiteRegionCharge P middle = 0 := by
  classical
  intro arena middle
  have hInside : arena ⊆ ambient.finsetCells := G.selected_arena_inside S hLo hHi
  have hMid : middle ⊆ (ambient.axisSlab 0 lo hi).finsetCells := by
    intro u hu
    obtain ⟨ha, hl, hh⟩ := Finset.mem_filter.mp hu
    have hb := (ambient.mem_finsetCells_iff u).mp (hInside ha)
    apply ((ambient.axisSlab 0 lo hi).mem_finsetCells_iff u).mpr
    refine Fin.cases ?_ (fun j => ?_)
    · exact ⟨hl, hh⟩
    · simpa [HalfOpenLatticeBox.axisSlab] using hb j.succ
  have hOrder : lo ≤ hi := by
    have hl := S.commonLower
    have hu := S.commonUpper
    omega
  have hCapDisjoint := (phaseCaps_partition ambient 0 lo hi hLo hOrder hHi).1.mono_right hMid
  have hCover : arena ⊆ phaseCapCells ambient 0 lo hi ∪ middle := by
    intro u hu
    by_cases hl : lo ≤ u 0
    · by_cases hh : u 0 < hi
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hu, hl, hh⟩)
      · apply Finset.mem_union_left
        apply Finset.mem_union_right
        have hb := (ambient.mem_finsetCells_iff u).mp (hInside hu)
        apply ((ambient.axisSlab 0 hi (ambient.upper 0)).mem_finsetCells_iff u).mpr
        refine Fin.cases ?_ (fun j => ?_)
        · change hi ≤ u 0 ∧ u 0 < ambient.upper 0
          exact ⟨by omega, (hb 0).2⟩
        · simpa [HalfOpenLatticeBox.axisSlab] using hb j.succ
    · apply Finset.mem_union_left
      apply Finset.mem_union_left
      have hb := (ambient.mem_finsetCells_iff u).mp (hInside hu)
      apply ((ambient.axisSlab 0 (ambient.lower 0) lo).mem_finsetCells_iff u).mpr
      refine Fin.cases ?_ (fun j => ?_)
      · change ambient.lower 0 ≤ u 0 ∧ u 0 < lo
        exact ⟨(hb 0).1, by omega⟩
      · simpa [HalfOpenLatticeBox.axisSlab] using hb j.succ
  refine ⟨hInside, hMid, hCapDisjoint, ?_, (G.physical_subset_selected_arena S).trans hCover,
    G.middle_charge_zero S hLength hGap hP hPeriod hPeriodMesh⟩
  exact Finset.Subset.antisymm
    (Finset.union_subset_union_right (Finset.filter_subset _ _))
    (Finset.union_subset Finset.subset_union_left hCover)

end ContinuousRectangleTilings
