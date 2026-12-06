import Theorems.RectangleTilingsFixedGapPlaneChart

/-! Retain literal bounded endpoint windows inside one actual free
plane-grid cell. Grid avoidance is stated on the unchanged window; no
new placement or movement of an old input is assumed. -/

set_option autoImplicit false
set_option maxHeartbeats 2100000
noncomputable section

namespace ContinuousRectangleTilings

open scoped Classical

theorem ExteriorFatChart.planeWindow_owner
    {mesh height : ℕ} {time : ℤ} {region : Finset (Site 3)}
    (A : ExteriorFatChart (mesh : ℤ) region) (lateral : Fin 2 → Finset ℤ)
    (hGrid : ∀ v, (A.cell v).IsGridCell (fullHeightPlaneLevels time height lateral))
    (T : HalfOpenLatticeBox 2) (margin : ℕ)
    (hPos : ∀ j, T.lower j < T.upper j)
    (hSeed : Fin.cons time T.lower ∈ region)
    (hAvoid : ∀ j q, q ∈ lateral j →
      q ≤ T.lower j - (margin : ℤ) ∨ T.upper j + (margin : ℤ) ≤ q) :
    ∃ v, T.IsNestedIn (tailLatticeBox (A.cell v)) ∧
      ∀ j, (margin : ℤ) ≤ T.lower j - (A.cell v).lower j.succ ∧
        (margin : ℤ) ≤ (A.cell v).upper j.succ - T.upper j := by
  obtain ⟨v, _, hv⟩ := Finset.mem_biUnion.mp (A.cover.symm ▸ hSeed)
  have hMargin : (0 : ℤ) ≤ margin := Int.natCast_nonneg _
  have bounds (j : Fin 2) : (margin : ℤ) ≤ T.lower j - (A.cell v).lower j.succ ∧
      (margin : ℤ) ≤ (A.cell v).upper j.succ - T.upper j := by
    have hAt := ((A.cell v).mem_finsetCells_iff _).mp hv j.succ
    change (A.cell v).lower j.succ ≤ T.lower j ∧ T.lower j < (A.cell v).upper j.succ at hAt
    have hL := (hGrid v j.succ).1
    have hU := (hGrid v j.succ).2.1
    change (A.cell v).lower j.succ ∈ lateral j at hL
    change (A.cell v).upper j.succ ∈ lateral j at hU
    have hp := hPos j
    rcases hAvoid j _ hL with hl | hl
    · rcases hAvoid j _ hU with hu | hu <;> omega
    · omega
  refine ⟨v, ?_, bounds⟩
  intro j
  have hm := bounds j
  have hp := hPos j
  change (A.cell v).lower j.succ ≤ T.lower j ∧ T.lower j ≤ T.upper j ∧ T.upper j ≤ (A.cell v).upper j.succ
  omega

theorem ExteriorFatChart.literalEndpointWindow_owner
    {mesh height : ℕ} {time : ℤ} {region : Finset (Site 3)}
    (A : ExteriorFatChart (mesh : ℤ) region) (lateral : Fin 2 → Finset ℤ)
    (hGrid : ∀ v, (A.cell v).IsGridCell (fullHeightPlaneLevels time height lateral))
    (R : HalfOpenLatticeBox 3) (margin : ℕ)
    (hNormal : time ≤ R.lower 0 ∧ R.lower 0 ≤ R.upper 0 ∧ R.upper 0 ≤ time + (height : ℤ))
    (hPos : ∀ j : Fin 2, R.lower j.succ < R.upper j.succ)
    (hSeed : Fin.cons time (tailLatticeBox R).lower ∈ region)
    (hAvoid : ∀ j : Fin 2, ∀ q, q ∈ lateral j →
      q ≤ R.lower j.succ - (margin : ℤ) ∨ R.upper j.succ + (margin : ℤ) ≤ q) :
    ∃ v, R.IsNestedIn (A.cell v) ∧
      ∀ j : Fin 2, (margin : ℤ) ≤ R.lower j.succ - (A.cell v).lower j.succ ∧
        (margin : ℤ) ≤ (A.cell v).upper j.succ - R.upper j.succ := by
  obtain ⟨v, hNested, hMargins⟩ := A.planeWindow_owner lateral hGrid (tailLatticeBox R) margin hPos hSeed hAvoid
  refine ⟨v, ?_, hMargins⟩
  intro j
  refine Fin.cases ?_ (fun k => hNested k) j
  obtain ⟨hl, hu⟩ := fullHeightPlaneLevels_movie (hGrid v)
  rw [hl, hu]
  exact hNormal

end ContinuousRectangleTilings
