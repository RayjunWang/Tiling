import Theorems.RectangleTilingsTwoSidedCohortCore

/-! Read the true array rooms from the selected, disjoint cohort combs. -/
set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings.LiteralCohortTags

open RectilinearNetworkSkeleton PrivateCohortComb

theorem twoSidedCohortArrayRooms_separated
    {ι : Type} {S : Finset ι} {level : ι → ℤ} {len : ι → ℕ} {start top : ℤ}
    (W : ∀ z, TwoSidedCohortComb (CohortSize S level len start top z))
    (order : ∀ z, Fin (CohortSize S level len start top z + 1) ≃
      ↥(cohortCombMembers S level len start top z))
    (q : Slot S level len start top → Site 3) (array : Cut S level len start top → Site 3)
    (hLabels : ∀ z j, (W z).roomSite (terminal j) =
      reindexSite cohortRoutingAxes ((order z j).val.elim q array))
    (mesh : ℕ) (hMesh : 0 < mesh)
    (hPair : Pairwise fun z u => Disjoint ((W z).physical mesh hMesh).arena ((W u).physical mesh hMesh).arena) :
    Pairwise fun z u => (placedGridCore mesh (array z)).SeparatedBy (placedGridCore mesh (array u)) (mesh : ℤ) := by
  have hInside (z : Cut S level len start top) :
      (placedGridRoom mesh (reindexSite cohortRoutingAxes (array z))).finsetCells ⊆
        ((W z).physical mesh hMesh).arena := by
    let j := cohortOutputIndex S level len start top order z
    have hTag : (order z j).val = .inr z := by
      unfold j cohortOutputIndex
      rw [Equiv.apply_symm_apply]
    have hSite := hLabels z j
    rw [hTag] at hSite
    intro x hx
    apply Finset.mem_biUnion.mpr
    refine ⟨Sum.inl (terminal j), Finset.mem_univ _, ?_⟩
    change x ∈ (placedGridRoom mesh ((W z).roomSite (terminal j))).finsetCells
    rwa [hSite]
  have hArray : Function.Injective array := by
    intro z u hLabel
    by_contra hne
    let R := placedGridRoom mesh (reindexSite cohortRoutingAxes (array z))
    have hInsideR : R.lower ∈ R.finsetCells := by
      apply (R.mem_finsetCells_iff _).mpr
      intro j
      have hm := Int.natCast_pos.mpr hMesh
      change R.lower j ≤ R.lower j ∧ R.lower j < R.lower j + 3 * (mesh : ℤ)
      omega
    have hLeft := hInside z hInsideR
    have hRight := hInside u (show R.lower ∈ (placedGridRoom mesh (reindexSite cohortRoutingAxes (array u))).finsetCells by
      rw [← hLabel]
      exact hInsideR)
    exact Finset.disjoint_left.mp (hPair hne) hLeft hRight
  intro z u hne
  have h := placedGridRoom_separated_of_distinct_sites mesh hMesh (fun he => hne (hArray he))
  have hNest (p : Site 3) (j : Fin 3) :
      (placedGridRoom mesh p).lower j ≤ (placedGridCore mesh p).lower j ∧
      (placedGridCore mesh p).upper j ≤ (placedGridRoom mesh p).upper j := by
    have hm := Int.natCast_nonneg mesh
    simp only [placedGridRoom, placedGridCore]
    omega
  obtain ⟨j, hj | hj⟩ := h
  · have hz := (hNest (array z) j).2
    have hu := (hNest (array u) j).1
    exact ⟨j, Or.inl (by omega)⟩
  · have hz := (hNest (array z) j).1
    have hu := (hNest (array u) j).2
    exact ⟨j, Or.inr (by omega)⟩

end ContinuousRectangleTilings.LiteralCohortTags
