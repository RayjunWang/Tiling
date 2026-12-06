import Theorems.RectangleTilingsFixedMeshPlaneChart

/-! Fixed-gap plane charts with literal ambient wall residues. Only
positive gaps between actual cuts are required. The full movie side,
not a tangential alignment assumption, supplies each cell's zero charge. -/

set_option autoImplicit false
set_option maxHeartbeats 3400000
noncomputable section

namespace ContinuousRectangleTilings

open scoped Classical

theorem exists_fixedGapPlaneExteriorChart {ι : Type}
    (mesh height : ℕ) (hMesh : 0 < mesh) (hHeight : mesh ≤ height) (time : ℤ)
    (B : HalfOpenLatticeBox 2) (I : Finset ι) (rib : ι → HalfOpenLatticeBox 2)
    (lateral : Fin 2 → Finset ℤ)
    (hNest : ∀ p ∈ I, (rib p).IsNestedIn B)
    (hPos : ∀ p ∈ I, ∀ j, (rib p).lower j < (rib p).upper j)
    (hNonspan : ∀ p ∈ I, ∀ j, B.lower j < (rib p).lower j ∨ (rib p).upper j < B.upper j)
    (hPair : (I : Set ι).Pairwise fun p q => (rib p).SeparatedBy (rib q) 1)
    (hWall : ∀ j, B.lower j ∈ lateral j ∧ B.upper j ∈ lateral j)
    (hRib : ∀ p ∈ I, ∀ j, (rib p).lower j ∈ lateral j ∧ (rib p).upper j ∈ lateral j)
    (hGap : ∀ j x y, x ∈ lateral j → y ∈ lateral j → x < y → (mesh : ℤ) ≤ y - x)
    (hFree : (B.finsetCells \ I.biUnion (fun p => (rib p).finsetCells)).Nonempty) :
    let ambient := tailPrismBox time height B
    let obstacle := fun p => tailPrismBox time height (rib p)
    let levels := fullHeightPlaneLevels time height lateral
    ∃ A : ExteriorFatChart (mesh : ℤ) (cohortCommonExterior ambient I obstacle),
      (∀ v, (A.cell v).IsGridCell levels) ∧
      ∀ v, (A.cell v).lower 0 = time ∧ (A.cell v).upper 0 = time + (height : ℤ) := by
  intro ambient obstacle levels
  have hH : (0 : ℤ) < height := Int.natCast_pos.mpr (hMesh.trans_le hHeight)
  have hNested (p : ι) (hp : p ∈ I) : (obstacle p).IsNestedIn ambient := by
    intro j
    refine Fin.cases ?_ (fun k => hNest p hp k) j
    change time ≤ time ∧ time ≤ time + (height : ℤ) ∧ time + (height : ℤ) ≤ time + (height : ℤ)
    exact ⟨le_rfl, by omega, le_rfl⟩
  have hPositive (p : ι) (hp : p ∈ I) : ∀ j, (obstacle p).lower j < (obstacle p).upper j := by
    intro j
    refine Fin.cases ?_ (fun k => hPos p hp k) j
    change time < time + (height : ℤ)
    omega
  have hNS (p : ι) (hp : p ∈ I) : ProjectedRodExterior.NonspanningTwo ambient (obstacle p) :=
    ⟨1, 2, by decide, hNonspan p hp 0, hNonspan p hp 1⟩
  have hSeparate : (I : Set ι).Pairwise fun p q => (obstacle p).SeparatedBy (obstacle q) 1 := by
    intro p hp q hq hne
    obtain ⟨j, hj⟩ := hPair hp hq hne
    exact ⟨j.succ, hj⟩
  have hNE : (cohortCommonExterior ambient I obstacle).Nonempty := by
    obtain ⟨u, hu⟩ := hFree
    refine ⟨Fin.cons time u, Finset.mem_sdiff.mpr ⟨?_, ?_⟩⟩
    · rw [show ambient = tailPrismBox time height B from rfl, ← tailPrismCells_box]
      exact (mem_tailPrismCells _ _ _ _).mpr ⟨le_rfl,
        by simpa only [Fin.cons_zero] using (lt_add_of_pos_right time hH), (Finset.mem_sdiff.mp hu).1⟩
    · intro h
      obtain ⟨p, hp, hpu⟩ := Finset.mem_biUnion.mp h
      rw [show obstacle p = tailPrismBox time height (rib p) from rfl, ← tailPrismCells_box] at hpu
      exact (Finset.mem_sdiff.mp hu).2 (Finset.mem_biUnion.mpr
        ⟨p, hp, ((mem_tailPrismCells _ _ _ _).mp hpu).2.2⟩)
  have hAmbient (j : Fin 3) : ambient.lower j ∈ levels j ∧ ambient.upper j ∈ levels j := by
    refine Fin.cases ?_ (fun k => hWall k) j
    simp [levels, fullHeightPlaneLevels, ambient, tailPrismBox]
  have hObstacle (p : ι) (hp : p ∈ I) (j : Fin 3) :
      (obstacle p).lower j ∈ levels j ∧ (obstacle p).upper j ∈ levels j := by
    refine Fin.cases ?_ (fun k => hRib p hp k) j
    simp [levels, fullHeightPlaneLevels, obstacle, tailPrismBox]
  have hCutGap (j : Fin 3) : ∀ x y, x ∈ levels j → y ∈ levels j → x < y → (mesh : ℤ) ≤ y - x := by
    refine Fin.cases ?_ (fun k => hGap k) j
    intro x y hx hy hxy
    simp only [levels, fullHeightPlaneLevels, Fin.cases_zero, Finset.mem_insert, Finset.mem_singleton] at hx hy
    have hh := Int.ofNat_le.mpr hHeight
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> omega
  let count := Finset.univ.sup fun j : Fin 3 => (levels j).card
  have hCount (j : Fin 3) : (levels j).card ≤ count :=
    Finset.le_sup (f := fun j : Fin 3 => (levels j).card) (Finset.mem_univ j)
  obtain ⟨n, cell, root, _, hCover, hDisjoint, hWidth, hGrid, hConnected⟩ :=
    exists_fatCohortCommonExterior_grid_with_grid levels ambient I obstacle count mesh hCount hAmbient hObstacle hCutGap
      (ProjectedRodExterior.connected_exterior I ambient obstacle hNested hPositive hNS hSeparate) hNE
  exact ⟨⟨n, cell, root, hCover, hDisjoint, hWidth, hConnected⟩,
    hGrid, fun v => fullHeightPlaneLevels_movie (hGrid v)⟩

theorem ExteriorFatChart.fullHeight_cell_charge_zero {P : Finset (Box 3)}
    (hP : TwoAxisCondition P) (M : ℕ+) (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ))
    {mesh height : ℕ} {time : ℤ} {region : Finset (Site 3)}
    (A : ExteriorFatChart (mesh : ℤ) region) (hMesh : 0 < mesh)
    (hFull : ∀ v, (A.cell v).lower 0 = time ∧ (A.cell v).upper 0 = time + (height : ℤ))
    (hPeriod : (M : ℕ) ∣ height) (v : Fin A.count) : finiteRegionCharge P (A.cell v).finsetCells = 0 := by
  apply hP.finiteRegionCharge_periodicSide_three M hM (A.cell v)
    (fun j => by have hw := A.width v j; have hm := Int.natCast_pos.mpr hMesh; omega) 0
  rw [(hFull v).1, (hFull v).2, add_sub_cancel_left]
  exact Int.natCast_dvd_natCast.mpr hPeriod

end ContinuousRectangleTilings
