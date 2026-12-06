import Theorems.RectangleTilingsNativeFreeCornerWindow

/-! Exact readback of a late receiver in the restored chart. -/
set_option autoImplicit false
set_option maxHeartbeats 2500000
noncomputable section

namespace ContinuousRectangleTilings

/-- Tube end sites in a chosen node can only come from a tube that
actually registers that node. The tube may also register an ambient face. -/
theorem TubeEndAttachment.not_mem_endSites_of_unregistered {ι : Type}
    {J : Finset ι} {B : HalfOpenLatticeBox 3} {node : ι → HalfOpenLatticeBox 3}
    {outer core : HalfOpenLatticeBox 3} {axis : Fin 3}
    (A : TubeEndAttachment J B node outer core axis) {p : ι}
    (hPair : ∀ q ∈ J, Disjoint (node p).cells (node q).cells)
    (hNest : (node p).IsNestedIn B) {x : Site 3} (hx : x ∈ (node p).cells) :
    x ∉ StraightCorridorShell.endSites outer core axis := by
  have hB : x ∈ B.cells := fun j => ⟨(hNest j).1.trans (hx j).1, (hx j).2.trans_le (hNest j).2.2⟩
  have hNo : x ∈ B.cells \ {u | ∃ q ∈ J, u ∈ (node q).cells} := by
    refine ⟨hB, ?_⟩
    rintro ⟨q, hq, ho⟩
    exact Set.disjoint_left.mp (hPair q hq) hx ho
  exact fun he => Set.disjoint_left.mp A.endSites_disjoint hNo he

/-- The true endpoint cell at a live native outside corner can be read
off before any other charts have been constructed or restored. -/
theorem exists_cornerReceiverGridCell {ι ε : Type}
    (I : Finset ι) (T : Finset ε) (B R : HalfOpenLatticeBox 3)
    (node : ι → HalfOpenLatticeBox 3) (core : ε → HalfOpenLatticeBox 3)
    (levels : Fin 3 → Finset ℤ) (i : Fin 3) (side : Bool)
    (hB : ∀ j, B.lower j ∈ levels j ∧ B.upper j ∈ levels j)
    (hNodes : ∀ p ∈ I, ∀ j, (node p).lower j ∈ levels j ∧ (node p).upper j ∈ levels j)
    (hCores : ∀ e ∈ T, ∀ j, (core e).lower j ∈ levels j ∧ (core e).upper j ∈ levels j)
    (hR : ∀ j, R.lower j ∈ levels j ∧ R.upper j ∈ levels j) (hPos : ∀ j, R.lower j < R.upper j) :
    let background := B.finsetCells \ (I.biUnion (fun p => (node p).finsetCells) ∪ T.biUnion fun e => (core e).finsetCells)
    enclosureFaceNeighborSite R i side ∈ background →
    ∃ C : HalfOpenLatticeBox 3, C.IsGridCell levels ∧ C.lower ∈ background ∧
      (if side then C.upper i = R.lower i else C.lower i = R.upper i) ∧
      ∀ j ≠ i, R.lower j = C.lower j ∧ C.upper j ≤ R.upper j := by
  intro background hCorner
  let x := enclosureFaceNeighborSite R i side
  have hx : x ∈ B.cells := (B.mem_finsetCells_iff _).mp (Finset.mem_sdiff.mp hCorner).1
  obtain ⟨C, hGrid, hxC⟩ := HalfOpenLatticeBox.exists_gridCell_containing levels x
    (fun j => ⟨B.lower j, (hB j).1, (hx j).1⟩) (fun j => ⟨B.upper j, (hB j).2, (hx j).2⟩)
  have hCL : C.lower ∈ C.cells := fun j => ⟨le_rfl, (hGrid j).2.2.1⟩
  have hCorner' : C.lower ∈ background := by
    have hIn := (hGrid.mem_box_iff hB hxC hCL).mp hx
    refine Finset.mem_sdiff.mpr ⟨(B.mem_finsetCells_iff _).mpr hIn, ?_⟩
    intro ho
    apply (Finset.mem_sdiff.mp hCorner).2
    rcases Finset.mem_union.mp ho with h | h
    · obtain ⟨p, hp, h⟩ := Finset.mem_biUnion.mp h
      exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨p, hp,
        ((node p).mem_finsetCells_iff _).mpr ((hGrid.mem_box_iff (hNodes p hp) hxC hCL).mpr
          (((node p).mem_finsetCells_iff _).mp h))⟩)
    · obtain ⟨e, he, h⟩ := Finset.mem_biUnion.mp h
      exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨e, he,
        ((core e).mem_finsetCells_iff _).mpr ((hGrid.mem_box_iff (hCores e he) hxC hCL).mpr
          (((core e).mem_finsetCells_iff _).mp h))⟩)
  have hTang (j : Fin 3) (hj : j ≠ i) : R.lower j = C.lower j ∧ C.upper j ≤ R.upper j := by
    have he := hxC j
    simp only [x, enclosureFaceNeighborSite, Function.update_of_ne hj] at he
    have hl := hGrid.level_outside (hR j).1
    have hu := hGrid.level_outside (hR j).2
    have h := hPos j
    omega
  refine ⟨C, hGrid, hCorner', ?_, hTang⟩
  · have h := hxC i
    cases side
    · have hh := hGrid.level_outside (hR i).2
      simp only [x, enclosureFaceNeighborSite, Function.update_self, Bool.false_eq_true, if_false] at h ⊢
      omega
    · have hh := hGrid.level_outside (hR i).1
      simp only [x, enclosureFaceNeighborSite, Function.update_self, if_true] at h ⊢
      omega

/-- A receiver at a live background corner remains a literal chart
cell after arbitrary extra chart cells are restored. Only the
background, which uses the common endpoint grid, must be aligned. -/
theorem ExteriorFatChart.exists_preservedCornerReceiver {ι ε : Type} {fat : ℤ}
    {region : Finset (Site 3)} (A : ExteriorFatChart fat region)
    (I : Finset ι) (T : Finset ε) (B R window : HalfOpenLatticeBox 3)
    (node : ι → HalfOpenLatticeBox 3) (core : ε → HalfOpenLatticeBox 3)
    (levels : Fin 3 → Finset ℤ) (i : Fin 3) (side : Bool) (required : ℤ)
    (hB : ∀ j, B.lower j ∈ levels j ∧ B.upper j ∈ levels j)
    (hNodes : ∀ p ∈ I, ∀ j, (node p).lower j ∈ levels j ∧ (node p).upper j ∈ levels j)
    (hCores : ∀ e ∈ T, ∀ j, (core e).lower j ∈ levels j ∧ (core e).upper j ∈ levels j)
    (hR : ∀ j, R.lower j ∈ levels j ∧ R.upper j ∈ levels j) (hPos : ∀ j, R.lower j < R.upper j)
    (hFat : required < fat)
    (hWindow : ∀ j ≠ i, window.lower j = R.lower j ∧ required < window.upper j - window.lower j) :
    let background := B.finsetCells \ (I.biUnion (fun p => (node p).finsetCells) ∪ T.biUnion fun e => (core e).finsetCells)
    enclosureFaceNeighborSite R i side ∈ background →
    (∀ C : HalfOpenLatticeBox 3, C.IsGridCell levels → C.lower ∈ background → ∃ v, A.cell v = C) →
    ∃ v, (if side then (A.cell v).upper i = R.lower i else (A.cell v).lower i = R.upper i) ∧
      (∀ j ≠ i, R.lower j = (A.cell v).lower j ∧ (A.cell v).upper j ≤ R.upper j) ∧
      ∀ j ≠ i, required < min (window.upper j) ((A.cell v).upper j) -
        max (window.lower j) ((A.cell v).lower j) := by
  intro background hCorner hKeep
  obtain ⟨C, hGrid, hCorner', hNormal, hTang⟩ :=
    exists_cornerReceiverGridCell I T B R node core levels i side hB hNodes hCores hR hPos hCorner
  obtain ⟨v, hv⟩ := hKeep C hGrid hCorner'
  refine ⟨v, by rw [hv]; exact hNormal, fun j hj => hv ▸ hTang j hj, ?_⟩
  · intro j hj
    obtain ⟨hLo, hHi⟩ := hWindow j hj
    have hEq := (hTang j hj).1
    have hWidth := A.width v j
    rw [hv] at hWidth ⊢
    rw [hLo, hEq, max_self]
    apply lt_sub_iff_add_lt.mpr
    apply lt_min <;> omega

end ContinuousRectangleTilings
