import Theorems.RectangleTilingsProjectedRodExterior
import Theorems.RectangleTilingsAttachExteriorCharts
import Theorems.RectangleTilingsPhaseMovieFirstProjection
import Theorems.RectangleTilingsMultiplesTiling

/-! A Cartesian plane endpoint atlas with fixed mesh clearance and any
finite number of aligned rectangular ribs. The mesh is an input, never
chosen from the number of cells. Every retained cell has the literal
whole movie interval. -/

set_option autoImplicit false
set_option maxHeartbeats 4200000
noncomputable section

namespace ContinuousRectangleTilings

open scoped Classical

def planeRibEndpointLevels {ι : Type} (B : HalfOpenLatticeBox 2) (I : Finset ι)
    (rib : ι → HalfOpenLatticeBox 2) (j : Fin 2) : Finset ℤ :=
  insert (B.lower j) (insert (B.upper j) (I.biUnion fun p => {(rib p).lower j, (rib p).upper j}))

def fullHeightPlaneLevels (time : ℤ) (height : ℕ) (lateral : Fin 2 → Finset ℤ) : Fin 3 → Finset ℤ :=
  Fin.cases {time, time + (height : ℤ)} lateral

theorem fullHeightPlaneLevels_movie {time : ℤ} {height : ℕ} {lateral : Fin 2 → Finset ℤ}
    {B : HalfOpenLatticeBox 3} (hGrid : B.IsGridCell (fullHeightPlaneLevels time height lateral)) :
    B.lower 0 = time ∧ B.upper 0 = time + (height : ℤ) := by
  obtain ⟨hl, hu, hlt, _⟩ := hGrid 0
  simp only [fullHeightPlaneLevels, Fin.cases_zero, Finset.mem_insert, Finset.mem_singleton] at hl hu
  rcases hl with hl | hl <;> rcases hu with hu | hu <;> omega

theorem planeRibEndpointLevels_phased {ι : Type} (mesh : ℕ)
    (B : HalfOpenLatticeBox 2) (I : Finset ι) (rib : ι → HalfOpenLatticeBox 2)
    (hB : ∀ j, B.upper j ≡ B.lower j [ZMOD (mesh : ℤ)])
    (hR : ∀ p ∈ I, ∀ j, (rib p).lower j ≡ B.lower j [ZMOD (mesh : ℤ)] ∧
      (rib p).upper j ≡ B.lower j [ZMOD (mesh : ℤ)]) :
    ∀ j x, x ∈ planeRibEndpointLevels B I rib j → x ≡ B.lower j [ZMOD (mesh : ℤ)] := by
  intro j x hx
  rcases Finset.mem_insert.mp hx with rfl | hx
  · exact Int.ModEq.refl _
  rcases Finset.mem_insert.mp hx with rfl | hx
  · exact hB j
  obtain ⟨p, hp, hx⟩ := Finset.mem_biUnion.mp hx
  rcases Finset.mem_insert.mp hx with rfl | hx
  · exact (hR p hp j).1
  · exact (Finset.mem_singleton.mp hx) ▸ (hR p hp j).2

theorem fullHeightPlaneLevels_gap (mesh height : ℕ) (time : ℤ)
    (lateral : Fin 2 → Finset ℤ) (phase : Site 2) (hHeight : mesh ≤ height)
    (hPhase : ∀ j x, x ∈ lateral j → x ≡ phase j [ZMOD (mesh : ℤ)]) :
    ∀ j x y, x ∈ fullHeightPlaneLevels time height lateral j →
      y ∈ fullHeightPlaneLevels time height lateral j → x < y → (mesh : ℤ) ≤ y - x := by
  intro j
  refine Fin.cases ?_ (fun k => ?_) j
  · intro x y hx hy hxy
    simp only [fullHeightPlaneLevels, Fin.cases_zero, Finset.mem_insert, Finset.mem_singleton] at hx hy
    have hh := Int.ofNat_le.mpr hHeight
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> omega
  · intro x y hx hy hxy
    have hx' := hPhase k x hx
    have hy' := hPhase k y hy
    exact Int.le_of_dvd (sub_pos.mpr hxy) (Int.modEq_iff_dvd.mp (hx'.trans hy'.symm))

theorem exists_fixedMeshPlaneExteriorChart {ι : Type}
    (mesh height : ℕ) (hMesh : 0 < mesh) (hHeight : mesh ≤ height) (time : ℤ)
    (B : HalfOpenLatticeBox 2) (I : Finset ι) (rib : ι → HalfOpenLatticeBox 2)
    (hNest : ∀ p ∈ I, (rib p).IsNestedIn B)
    (hPos : ∀ p ∈ I, ∀ j, (rib p).lower j < (rib p).upper j)
    (hNonspan : ∀ p ∈ I, ∀ j, B.lower j < (rib p).lower j ∨ (rib p).upper j < B.upper j)
    (hPair : (I : Set ι).Pairwise fun p q => (rib p).SeparatedBy (rib q) 1)
    (hBPhase : ∀ j, B.upper j ≡ B.lower j [ZMOD (mesh : ℤ)])
    (hRPhase : ∀ p ∈ I, ∀ j, (rib p).lower j ≡ B.lower j [ZMOD (mesh : ℤ)] ∧
      (rib p).upper j ≡ B.lower j [ZMOD (mesh : ℤ)])
    (hFree : (B.finsetCells \ I.biUnion (fun p => (rib p).finsetCells)).Nonempty) :
    let ambient := tailPrismBox time height B
    let obstacle := fun p => tailPrismBox time height (rib p)
    let levels := fullHeightPlaneLevels time height (planeRibEndpointLevels B I rib)
    ∃ A : ExteriorFatChart (mesh : ℤ) (cohortCommonExterior ambient I obstacle),
      (∀ v, (A.cell v).IsGridCell levels) ∧
      (∀ v, (A.cell v).lower 0 = time ∧ (A.cell v).upper 0 = time + (height : ℤ)) ∧
      ∀ v (j : Fin 2), (mesh : ℤ) ∣ (A.cell v).upper j.succ - (A.cell v).lower j.succ := by
  intro ambient obstacle levels
  have hH : (0 : ℤ) < height := Int.natCast_pos.mpr (hMesh.trans_le hHeight)
  have hNested (p : ι) (hp : p ∈ I) : (obstacle p).IsNestedIn ambient := by
    intro j
    refine Fin.cases ?_ (fun k => ?_) j
    · change time ≤ time ∧ time ≤ time + (height : ℤ) ∧ time + (height : ℤ) ≤ time + (height : ℤ)
      exact ⟨le_rfl, by omega, le_rfl⟩
    · exact hNest p hp k
  have hPositive (p : ι) (hp : p ∈ I) : ∀ j, (obstacle p).lower j < (obstacle p).upper j := by
    intro j
    refine Fin.cases ?_ (fun k => ?_) j
    · change time < time + (height : ℤ)
      omega
    · exact hPos p hp k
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
      exact (mem_tailPrismCells _ _ _ _).mpr ⟨le_rfl, by simpa only [Fin.cons_zero] using (lt_add_of_pos_right time hH), (Finset.mem_sdiff.mp hu).1⟩
    · intro h
      obtain ⟨p, hp, hpu⟩ := Finset.mem_biUnion.mp h
      rw [show obstacle p = tailPrismBox time height (rib p) from rfl, ← tailPrismCells_box] at hpu
      exact (Finset.mem_sdiff.mp hu).2 (Finset.mem_biUnion.mpr
        ⟨p, hp, ((mem_tailPrismCells _ _ _ _).mp hpu).2.2⟩)
  have hAmbient (j : Fin 3) : ambient.lower j ∈ levels j ∧ ambient.upper j ∈ levels j := by
    refine Fin.cases ?_ (fun k => ?_) j
    · simp [levels, fullHeightPlaneLevels, ambient, tailPrismBox]
    · exact ⟨Finset.mem_insert_self _ _, Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)⟩
  have hObstacle (p : ι) (hp : p ∈ I) (j : Fin 3) :
      (obstacle p).lower j ∈ levels j ∧ (obstacle p).upper j ∈ levels j := by
    refine Fin.cases ?_ (fun k => ?_) j
    · simp [levels, fullHeightPlaneLevels, obstacle, tailPrismBox]
    · exact ⟨Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr
          ⟨p, hp, Finset.mem_insert_self _ _⟩)),
        Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr
          ⟨p, hp, Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩))⟩
  let count := Finset.univ.sup fun j : Fin 3 => (levels j).card
  have hCount (j : Fin 3) : (levels j).card ≤ count :=
    Finset.le_sup (f := fun j : Fin 3 => (levels j).card) (Finset.mem_univ j)
  obtain ⟨n, cell, root, _, hCover, hDisjoint, hWidth, hGrid, hConnected⟩ :=
    exists_fatCohortCommonExterior_grid_with_grid levels ambient I obstacle count mesh hCount hAmbient hObstacle
      (fullHeightPlaneLevels_gap mesh height time _ B.lower hHeight
        (planeRibEndpointLevels_phased mesh B I rib hBPhase hRPhase))
      (ProjectedRodExterior.connected_exterior I ambient obstacle hNested hPositive hNS hSeparate) hNE
  let A : ExteriorFatChart (mesh : ℤ) (cohortCommonExterior ambient I obstacle) :=
    ⟨n, cell, root, hCover, hDisjoint, hWidth, hConnected⟩
  refine ⟨A, hGrid, fun v => fullHeightPlaneLevels_movie (hGrid v), ?_⟩
  intro v j
  have hl := (hGrid v j.succ).1
  have hu := (hGrid v j.succ).2.1
  have hPhase := planeRibEndpointLevels_phased mesh B I rib hBPhase hRPhase
  exact Int.modEq_iff_dvd.mp ((hPhase j _ hl).trans (hPhase j _ hu).symm)

end ContinuousRectangleTilings
