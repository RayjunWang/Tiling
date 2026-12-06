import Theorems.RectangleTilingsPhaseResolvedTransport

/-! Exact projected balance for a processor with aligned literal obstacles. -/

set_option autoImplicit false
set_option maxHeartbeats 2100000
noncomputable section

namespace ContinuousRectangleTilings

/-- At a common active period block, disjointness of literal carriers
implies disjointness of the projected boxes, even when inactive
projections overlap. -/
theorem aligned_active_boxes_pairwiseDisjoint {ι : Type*} (i : Fin 4)
    (M : ℕ) (hM : 0 < M) (z : ℤ)
    (I : Finset ι) (lower : ι → ℤ) (width : ι → ℕ) (base : ι → Finset (Site 3))
    (hDis : (I : Set ι).PairwiseDisjoint (fun p => extrudedRegion i (lower p) (width p) (base p))) :
    ((I.filter fun p => lower p ≤ z ∧ z + (M : ℤ) ≤ lower p + (width p : ℤ) : Finset ι) : Set ι).PairwiseDisjoint base := by
  classical
  intro p hp q hq hne
  obtain ⟨hp, hpl, hph⟩ := Finset.mem_filter.mp hp
  obtain ⟨hq, hql, hqh⟩ := Finset.mem_filter.mp hq
  apply Finset.disjoint_left.mpr
  intro v hP hQ
  let u : Site 4 := Fin.insertNth (α := fun _ : Fin 4 => ℤ) i z v
  have hUL : u i = z := Fin.insertNth_apply_same (α := fun _ : Fin 4 => ℤ) _ _ _
  have hV : Fin.removeNth i u = v := Fin.removeNth_insertNth (α := fun _ : Fin 4 => ℤ) _ _ _
  have hT : (0 : ℤ) < (M : ℤ) := by exact_mod_cast hM
  have huP : u ∈ extrudedRegion i (lower p) (width p) (base p) := by
    rw [mem_extrudedRegion, hUL, hV]
    exact ⟨hpl, by omega, hP⟩
  have huQ : u ∈ extrudedRegion i (lower q) (width q) (base q) := by
    rw [mem_extrudedRegion, hUL, hV]
    exact ⟨hql, by omega, hQ⟩
  exact Finset.disjoint_left.mp (hDis hp hq hne) huP huQ

/-- The projected processor domain is neutral from the literal
periodic sides of the ambient and every active obstacle. Each box
may use a different periodic side. -/
theorem TwoAxisCondition.periodicProcessorDomain_zero_three {Q : Finset (Box 3)} {ι : Type*}
    (hQ : TwoAxisCondition Q) (M : ℕ) (hM : ∀ R ∈ Q, ∀ j, (R j : ℕ) ∣ M)
    (B : HalfOpenLatticeBox 3) (stationary : Finset ι) (H : ι → HalfOpenLatticeBox 3)
    (hB : ∀ j, B.lower j ≤ B.upper j) (hBPer : ∃ j, (M : ℤ) ∣ B.upper j - B.lower j)
    (hNest : ∀ p ∈ stationary, (H p).IsNestedIn B)
    (hPer : ∀ p ∈ stationary, ∃ j, (M : ℤ) ∣ (H p).upper j - (H p).lower j)
    (hDis : (stationary : Set ι).PairwiseDisjoint (fun p => (H p).finsetCells)) :
    finiteRegionCharge Q (B.finsetCells \ stationary.biUnion (fun p => (H p).finsetCells)) = 0 := by
  obtain ⟨j, hj⟩ := hBPer
  have hSub : (stationary.biUnion fun p => (H p).finsetCells) ⊆ B.finsetCells :=
    Finset.biUnion_subset.mpr (fun p hp => (hNest p hp).finsetCells_subset)
  have hOld : finiteRegionCharge Q (stationary.biUnion fun p => (H p).finsetCells) = 0 := by
    unfold finiteRegionCharge
    rw [Finset.sum_biUnion hDis]
    apply Finset.sum_eq_zero
    intro p hp
    obtain ⟨k, hk⟩ := hPer p hp
    exact hQ.finiteRegionCharge_periodicSide_three M hM (H p) (fun j => (hNest p hp j).2.1) k hk
  rw [finiteRegionCharge_sdiff_of_subset _ _ _ hSub,
    hQ.finiteRegionCharge_periodicSide_three M hM B hB j hj, hOld, sub_self]

end ContinuousRectangleTilings
