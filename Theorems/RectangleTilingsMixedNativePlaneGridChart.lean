import Theorems.RectangleTilingsActualSingleMoveEndpointSeeds
import Theorems.RectangleTilingsActualNativeContinuingExterior

/-! Preserve an arbitrary actual connected native obstacle union while
adding the separated continuing rods. The resulting fixed-grid atlas
has no separation requirement among adjacent native primitives. -/

set_option autoImplicit false
set_option maxHeartbeats 3300000
noncomputable section

namespace ContinuousRectangleTilings

open scoped Classical

theorem cohortCommonExterior_disjSum {ι κ : Type}
    (B : HalfOpenLatticeBox 3) (I : Finset ι) (W : ι → HalfOpenLatticeBox 3)
    (J : Finset κ) (E : κ → HalfOpenLatticeBox 3) :
    cohortCommonExterior B (I.disjSum J) (Sum.elim W E) =
      B.finsetCells \ ((I.biUnion fun p => (W p).finsetCells) ∪ J.biUnion (fun p => (E p).finsetCells)) := by
  ext u
  simp only [cohortCommonExterior, Finset.mem_sdiff, Finset.mem_union, Finset.mem_biUnion, Finset.mem_disjSum]
  constructor
  · rintro ⟨hu, hNo⟩
    refine ⟨hu, ?_⟩
    rintro (⟨p, hp, hu⟩ | ⟨p, hp, hu⟩)
    · exact hNo ⟨Sum.inl p, Or.inl ⟨p, hp, rfl⟩, hu⟩
    · exact hNo ⟨Sum.inr p, Or.inr ⟨p, hp, rfl⟩, hu⟩
  · rintro ⟨hu, hNo⟩
    refine ⟨hu, ?_⟩
    rintro ⟨p, (⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩), hp⟩
    · exact hNo (Or.inl ⟨q, hq, hp⟩)
    · exact hNo (Or.inr ⟨q, hq, hp⟩)

theorem exists_mixedNativePlaneGridChart {ι κ : Type}
    (mesh height : ℕ) (hHeight : mesh ≤ height) (time : ℤ)
    (B : HalfOpenLatticeBox 2) (I : Finset ι) (W : ι → HalfOpenLatticeBox 2)
    (J : Finset κ) (E : κ → HalfOpenLatticeBox 2) (lateral : Fin 2 → Finset ℤ) :
    let ambient := tailPrismBox time height B
    let native := fun p => tailPrismBox time height (W p)
    let foreign := fun p => tailPrismBox time height (E p)
    let region := ambient.finsetCells \ ((I.biUnion fun p => (native p).finsetCells) ∪ J.biUnion (fun p => (foreign p).finsetCells))
    RegionPathConnected LatticeUnitAdjacent (ambient.cells \ ((I.biUnion fun p => (native p).finsetCells) : Set (Site 3))) →
    (ambient.finsetCells \ I.biUnion (fun p => (native p).finsetCells)).Nonempty →
    (∀ p ∈ J, (foreign p).IsNestedIn ambient) →
    (∀ p ∈ J, ∀ j, (foreign p).lower j < (foreign p).upper j) →
    (∀ p ∈ J, ProjectedRodExterior.NonspanningTwo ambient (foreign p)) →
    ((J : Set κ).Pairwise fun p q => (foreign p).SeparatedBy (foreign q) 1) →
    (∀ p ∈ J, ∀ q ∈ I, (foreign p).SeparatedBy (native q) 1) →
    (∀ j, B.lower j ∈ lateral j ∧ B.upper j ∈ lateral j) →
    (∀ p ∈ I, ∀ j, (W p).lower j ∈ lateral j ∧ (W p).upper j ∈ lateral j) →
    (∀ p ∈ J, ∀ j, (E p).lower j ∈ lateral j ∧ (E p).upper j ∈ lateral j) →
    (∀ j x y, x ∈ lateral j → y ∈ lateral j → x < y → (mesh : ℤ) ≤ y - x) →
    ∃ A : ExteriorFatChart (mesh : ℤ) region,
      (∀ v, (A.cell v).IsGridCell (fullHeightPlaneLevels time height lateral)) ∧
      ∀ v, (A.cell v).lower 0 = time ∧ (A.cell v).upper 0 = time + (height : ℤ) := by
  intro ambient native foreign region hNativePath hNativeNE hNest hPos hNS hPair hClear hWall hWGrid hEGrid hGap
  obtain ⟨hConnected, hNE⟩ := actualNativeExterior_removeContinuingRods ambient I native J foreign
    hNativePath hNativeNE hNest hPos hNS hPair hClear
  have hRead : cohortCommonExterior ambient (I.disjSum J) (Sum.elim native foreign) = region :=
    cohortCommonExterior_disjSum ambient I native J foreign
  have hRegionSet : (region : Set (Site 3)) = ambient.cells \
      ((I.biUnion (fun p => (native p).finsetCells) ∪ J.biUnion (fun p => (foreign p).finsetCells)) : Set (Site 3)) := by
    ext u
    simp only [region, Finset.mem_coe, Finset.mem_sdiff, HalfOpenLatticeBox.mem_finsetCells_iff,
      Set.mem_diff, Finset.mem_union, Set.mem_union]
  have hConnected' : RegionPathConnected LatticeUnitAdjacent (region : Set (Site 3)) := by
    rw [hRegionSet]
    simpa only [Finset.coe_union] using hConnected
  have hRegionPath : RegionPathConnected WireGridAdjacent (region : Set (Site 3)) := by
    intro x y hx hy
    apply Relation.ReflTransGen.mono ?_ (hConnected' hx hy)
    rintro u v ⟨hu, hv, j, hs, he⟩
    exact ⟨hu, hv, j, hs.imp Eq.symm Eq.symm, he⟩
  have hGrid (p : ι ⊕ κ) (hp : p ∈ I.disjSum J) (j : Fin 2) :
      ((Sum.elim W E) p).lower j ∈ lateral j ∧ ((Sum.elim W E) p).upper j ∈ lateral j := by
    cases p with
    | inl p => exact hWGrid p (Finset.inl_mem_disjSum.mp hp) j
    | inr p => exact hEGrid p (Finset.inr_mem_disjSum.mp hp) j
  have hCombined : (fun p => tailPrismBox time height ((Sum.elim W E) p)) = Sum.elim native foreign := by
    funext p
    cases p <;> rfl
  have hPath' : RegionPathConnected WireGridAdjacent
      (cohortCommonExterior ambient (I.disjSum J) (fun p => tailPrismBox time height ((Sum.elim W E) p)) : Set (Site 3)) := by
    rw [hCombined, hRead]
    exact hRegionPath
  have hNE' : (cohortCommonExterior ambient (I.disjSum J) (fun p => tailPrismBox time height ((Sum.elim W E) p))).Nonempty := by
    rw [hCombined, hRead]
    exact hNE
  have result := exists_fixedGapPlaneChart_of_connected mesh height hHeight time B
    (I.disjSum J) (Sum.elim W E) lateral hWall hGrid hGap hPath' hNE'
  rw [hCombined, hRead] at result
  exact result

end ContinuousRectangleTilings
