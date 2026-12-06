import Theorems.RectangleTilingsActualEventArenaGeometry

/-! The late part of each literal cohort consists of its own exact lead and regular cells. -/
set_option autoImplicit false
set_option maxHeartbeats 4300000
noncomputable section

namespace ContinuousRectangleTilings.LiteralCohortTags

open RectilinearNetworkSkeleton PrivateCohortComb

theorem actualEventLateRegions_geometry {ι : Type}
    (S : Finset ι) (level : ι → ℤ) (len : ι → ℕ) (start top : ℤ)
    (W : ∀ z, TwoSidedCohortComb (CohortSize S level len start top z))
    (order : ∀ z, Fin (CohortSize S level len start top z + 1) ≃
      ↥(cohortCombMembers S level len start top z))
    (side : Slot S level len start top → Bool)
    (T : ℕ) (hT : 0 < T)
    (B : HalfOpenLatticeBox 3) (R : ↥S → HalfOpenLatticeBox 3)
    (q : Slot S level len start top → Site 3) (stationary : Finset (Site 3)) :
    let own := eventOwner S level len start top
    let L := twoSidedCohortLayout S level len start top W order side T hT
    let leads (t : Slot S level len start top) := nativeWideLeadTube (R (own t)) T (q t) (side t) true
    let tubes (t : Slot S level len start top) := nativeWideLeadTube (R (own t)) T (q t) (side t) false
    let late (z : Cut S level len start top) := (L z).innerNetwork ∪
      Finset.univ.biUnion (fun t : CohortNative z => (leads t.val).finsetCells)
    (∀ z, (L z).arena ⊆ B.finsetCells \ stationary) →
    (∀ z v, Disjoint (L z).arena (R v).finsetCells) →
    (Pairwise fun z w => Disjoint (L z).arena (L w).arena) →
    (∀ t, (tubes t).finsetCells ⊆ B.finsetCells \ stationary) →
    (∀ t v, Disjoint (tubes t).finsetCells (R v).finsetCells) →
    (∀ z t, Disjoint (L z).arena (tubes t).finsetCells) →
    (Pairwise fun t u => Disjoint (tubes t).finsetCells (tubes u).finsetCells) →
    (∀ t, (T : ℤ) ≤ (nativeWideLeadEnds (R (own t)) T (q t) (side t)).2 -
      (nativeWideLeadEnds (R (own t)) T (q t) (side t)).1) →
    (∀ z, late z ⊆ B.finsetCells \ stationary) ∧
      (∀ z v, Disjoint (late z) (R v).finsetCells) ∧
      Pairwise fun z w => Disjoint (late z) (late w) := by
  classical
  intro own L leads tubes late hLa hLR hLP hTa hTR hLT hTP hDepth
  have inner_in (z : Cut S level len start top) : (L z).innerNetwork ⊆ (L z).arena := by
    rw [← ((L z).partition (Int.natCast_pos.mpr hT)).2]
    exact Finset.subset_union_right
  have lead_in (t : Slot S level len start top) : (leads t).finsetCells ⊆ (tubes t).finsetCells := by
    have h := nativeWideLead_shell (R (own t)) T (q t) (side t) (hDepth t)
    exact (h.nested (Int.natCast_nonneg T)).finsetCells_subset
  refine ⟨?_, ?_, ?_⟩
  · intro z
    exact Finset.union_subset ((inner_in z).trans (hLa z))
      (Finset.biUnion_subset.mpr fun t _ => (lead_in t.val).trans (hTa t.val))
  · intro z v
    apply Finset.disjoint_union_left.mpr
    refine ⟨(hLR z v).mono_left (inner_in z), ?_⟩
    apply Finset.disjoint_left.mpr
    intro x hx hr
    obtain ⟨t, _, ht⟩ := Finset.mem_biUnion.mp hx
    exact Finset.disjoint_left.mp (hTR t.val v) (lead_in t.val ht) hr
  · intro z w hne
    apply Finset.disjoint_left.mpr
    intro x hx hy
    rcases Finset.mem_union.mp hx with h | h <;> rcases Finset.mem_union.mp hy with k | k
    · exact Finset.disjoint_left.mp (hLP hne) (inner_in z h) (inner_in w k)
    · obtain ⟨u, _, hu⟩ := Finset.mem_biUnion.mp k
      exact Finset.disjoint_left.mp (hLT z u.val) (inner_in z h) (lead_in u.val hu)
    · obtain ⟨t, _, ht⟩ := Finset.mem_biUnion.mp h
      exact Finset.disjoint_left.mp (hLT w t.val) (inner_in w k) (lead_in t.val ht)
    · obtain ⟨t, _, ht⟩ := Finset.mem_biUnion.mp h
      obtain ⟨u, _, hu⟩ := Finset.mem_biUnion.mp k
      have he : t.val ≠ u.val := fun eq =>
        Finset.disjoint_left.mp (groups_pairwiseDisjoint S level len start top hne) t.property (eq.symm ▸ u.property)
      exact Finset.disjoint_left.mp (hTP he) (lead_in t.val ht) (lead_in u.val hu)

end ContinuousRectangleTilings.LiteralCohortTags

