import Theorems.RectangleTilingsSharedWindowPlaneGrid

/-! Select one grid phase before the stationary rib family is rounded.
Every subsequently compatible literal rib family yields a connected
fixed-mesh chart retaining both unchanged endpoint windows. -/

set_option autoImplicit false
set_option maxHeartbeats 3800000
noncomputable section

namespace ContinuousRectangleTilings

open scoped Classical

theorem exists_sharedWindowPlaneExteriorChart (period mesh bound depth height : ℕ)
    (hPeriod : 0 < period) (hMesh : twoWindowGridPhaseWidth period bound depth ≤ mesh)
    (hHeight : mesh ≤ height) (time : ℤ)
    (B : HalfOpenLatticeBox 2) (window : Bool → HalfOpenLatticeBox 2) (residue : Site 2)
    (hSpan : ∀ j, (mesh : ℤ) ≤ B.upper j - B.lower j)
    (hWidth : ∀ w j, (window w).upper j - (window w).lower j ≤ (bound : ℤ))
    (hPos : ∀ w j, (window w).lower j < (window w).upper j)
    (hWalls : ∀ w j, B.lower j + (depth : ℤ) ≤ (window w).lower j ∧
      (window w).upper j + (depth : ℤ) ≤ B.upper j) :
    ∃ phase : Site 2, (∀ j, 0 ≤ phase j ∧ phase j < (mesh : ℤ) ∧
      phase j ≡ residue j [ZMOD (period : ℤ)]) ∧
    let lateral := fun j => wallTrimmedGridCuts (B.lower j) (B.upper j) (phase j) mesh
    ∀ {ι : Type} (I : Finset ι) (rib : ι → HalfOpenLatticeBox 2),
    (∀ p ∈ I, (rib p).IsNestedIn B) →
    (∀ p ∈ I, ∀ j, (rib p).lower j < (rib p).upper j) →
    (∀ p ∈ I, ∀ j, B.lower j < (rib p).lower j ∨ (rib p).upper j < B.upper j) →
    ((I : Set ι).Pairwise fun p q => (rib p).SeparatedBy (rib q) 1) →
    (∀ p ∈ I, ∀ j, (rib p).lower j ∈ lateral j ∧ (rib p).upper j ∈ lateral j) →
    (∀ w, Disjoint (window w).finsetCells (I.biUnion fun p => (rib p).finsetCells)) →
    let ambient := tailPrismBox time height B
    let obstacle := fun p => tailPrismBox time height (rib p)
    ∃ A : ExteriorFatChart (mesh : ℤ) (cohortCommonExterior ambient I obstacle),
      (∀ v, (A.cell v).IsGridCell (fullHeightPlaneLevels time height lateral)) ∧
      (∀ v, (A.cell v).lower 0 = time ∧ (A.cell v).upper 0 = time + (height : ℤ)) ∧
      ∀ w, ∃ v, (window w).IsNestedIn (tailLatticeBox (A.cell v)) ∧
        ∀ j, (depth : ℤ) ≤ (window w).lower j - (A.cell v).lower j.succ ∧
          (depth : ℤ) ≤ (A.cell v).upper j.succ - (window w).upper j := by
  obtain ⟨phase, hPhase, hWallsGrid, hGaps, hAvoid⟩ :=
    exists_sharedWindowPlaneGrid period mesh bound depth hPeriod hMesh B window residue hSpan hWidth hWalls
  refine ⟨phase, hPhase, ?_⟩
  intro lateral ι I rib hNest hRibPos hNS hPair hCuts hDisjoint ambient obstacle
  have hMeshPos : 0 < mesh := by
    dsimp only [twoWindowGridPhaseWidth, endpointAvoidanceWidth] at hMesh
    omega
  have hHeightPos : (0 : ℤ) < height := Int.natCast_pos.mpr (hMeshPos.trans_le hHeight)
  have hDepth : (0 : ℤ) ≤ depth := Int.natCast_nonneg _
  have window_nested (w : Bool) : (window w).IsNestedIn B := by
    intro j
    have hb := hWalls w j
    have hp := hPos w j
    exact ⟨by omega, hp.le, by omega⟩
  have window_seed (w : Bool) : (window w).lower ∈ B.finsetCells \ I.biUnion (fun p => (rib p).finsetCells) := by
    have hs : (window w).lower ∈ (window w).finsetCells :=
      ((window w).mem_finsetCells_iff _).mpr (fun j => ⟨le_rfl, hPos w j⟩)
    exact Finset.mem_sdiff.mpr ⟨(window_nested w).finsetCells_subset hs,
      fun h => Finset.disjoint_left.mp (hDisjoint w) hs h⟩
  obtain ⟨A, hGrid, hFull⟩ := exists_fixedGapPlaneExteriorChart mesh height hMeshPos hHeight time B I rib lateral
    hNest hRibPos hNS hPair hWallsGrid hCuts hGaps ⟨_, window_seed false⟩
  refine ⟨A, hGrid, hFull, ?_⟩
  intro w
  apply A.planeWindow_owner lateral hGrid (window w) depth (hPos w) _ (hAvoid w)
  refine Finset.mem_sdiff.mpr ⟨?_, ?_⟩
  · rw [← tailPrismCells_box]
    exact (mem_tailPrismCells _ _ _ _).mpr ⟨le_rfl,
      by simpa only [Fin.cons_zero] using (lt_add_of_pos_right time hHeightPos), (Finset.mem_sdiff.mp (window_seed w)).1⟩
  · intro h
    obtain ⟨p, hp, hpu⟩ := Finset.mem_biUnion.mp h
    change Fin.cons time (window w).lower ∈ (tailPrismBox time height (rib p)).finsetCells at hpu
    rw [← tailPrismCells_box] at hpu
    exact (Finset.mem_sdiff.mp (window_seed w)).2 (Finset.mem_biUnion.mpr
      ⟨p, hp, ((mem_tailPrismCells _ _ _ _).mp hpu).2.2⟩)

end ContinuousRectangleTilings
