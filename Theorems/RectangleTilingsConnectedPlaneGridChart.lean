import Theorems.RectangleTilingsSharedWindowPlaneChart

/-! The fixed grid accepts an actual connected exterior of an arbitrary
literal obstacle union. Adjacent or overlapping native primitives need
no artificial pairwise separation. -/

set_option autoImplicit false
set_option maxHeartbeats 2500000
noncomputable section

namespace ContinuousRectangleTilings

open scoped Classical

theorem exists_fixedGapPlaneChart_of_connected {ι : Type}
    (mesh height : ℕ) (hHeight : mesh ≤ height) (time : ℤ)
    (B : HalfOpenLatticeBox 2) (I : Finset ι) (rib : ι → HalfOpenLatticeBox 2)
    (lateral : Fin 2 → Finset ℤ)
    (hWall : ∀ j, B.lower j ∈ lateral j ∧ B.upper j ∈ lateral j)
    (hRib : ∀ p ∈ I, ∀ j, (rib p).lower j ∈ lateral j ∧ (rib p).upper j ∈ lateral j)
    (hGap : ∀ j x y, x ∈ lateral j → y ∈ lateral j → x < y → (mesh : ℤ) ≤ y - x)
    (hConnected : RegionPathConnected WireGridAdjacent
      (cohortCommonExterior (tailPrismBox time height B) I (fun p => tailPrismBox time height (rib p)) : Set (Site 3)))
    (hNE : (cohortCommonExterior (tailPrismBox time height B) I (fun p => tailPrismBox time height (rib p))).Nonempty) :
    ∃ A : ExteriorFatChart (mesh : ℤ)
      (cohortCommonExterior (tailPrismBox time height B) I (fun p => tailPrismBox time height (rib p))),
      (∀ v, (A.cell v).IsGridCell (fullHeightPlaneLevels time height lateral)) ∧
      ∀ v, (A.cell v).lower 0 = time ∧ (A.cell v).upper 0 = time + (height : ℤ) := by
  let levels := fullHeightPlaneLevels time height lateral
  have hAmbient (j : Fin 3) : (tailPrismBox time height B).lower j ∈ levels j ∧
      (tailPrismBox time height B).upper j ∈ levels j := by
    refine Fin.cases ?_ (fun k => hWall k) j
    simp [levels, fullHeightPlaneLevels, tailPrismBox]
  have hObstacle (p : ι) (hp : p ∈ I) (j : Fin 3) :
      (tailPrismBox time height (rib p)).lower j ∈ levels j ∧
      (tailPrismBox time height (rib p)).upper j ∈ levels j := by
    refine Fin.cases ?_ (fun k => hRib p hp k) j
    simp [levels, fullHeightPlaneLevels, tailPrismBox]
  have hCutGap (j : Fin 3) : ∀ x y, x ∈ levels j → y ∈ levels j → x < y → (mesh : ℤ) ≤ y - x := by
    refine Fin.cases ?_ (fun k => hGap k) j
    intro x y hx hy hxy
    simp only [levels, fullHeightPlaneLevels, Fin.cases_zero, Finset.mem_insert, Finset.mem_singleton] at hx hy
    have hh := Int.ofNat_le.mpr hHeight
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> omega
  let count := Finset.univ.sup fun j : Fin 3 => (levels j).card
  have hCount (j : Fin 3) : (levels j).card ≤ count :=
    Finset.le_sup (f := fun j : Fin 3 => (levels j).card) (Finset.mem_univ j)
  obtain ⟨n, cell, root, _, hCover, hDisjoint, hWidth, hGrid, hPath⟩ :=
    exists_fatCohortCommonExterior_grid_with_grid levels _ I _ count mesh hCount hAmbient hObstacle hCutGap hConnected hNE
  exact ⟨⟨n, cell, root, hCover, hDisjoint, hWidth, hPath⟩,
    hGrid, fun v => fullHeightPlaneLevels_movie (hGrid v)⟩

end ContinuousRectangleTilings
