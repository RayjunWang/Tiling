import Theorems.RectangleTilingsActualEventLateRegions
import Theorems.RectangleTilingsActualTwoSidedEventAtlas

/-! The actual common atlas and its guarded tubes supply all late cohort separations. -/
set_option autoImplicit false
set_option maxHeartbeats 6400000
noncomputable section

namespace ContinuousRectangleTilings.LiteralCohortTags

open RectilinearNetworkSkeleton PrivateCohortComb

private theorem finiteCells_subset_paletteHalo {R : HalfOpenLatticeBox 3} :
    R.finsetCells ⊆ (paletteHalo R 1).finsetCells := by
  intro x hx
  have h := (R.mem_finsetCells_iff x).mp hx
  apply ((paletteHalo R 1).mem_finsetCells_iff x).mpr
  intro j
  have e := h j
  simp [paletteHalo] at e ⊢
  omega

theorem actualEventLateRegions_from_atlas {ι σ : Type} [Fintype σ]
    (S : Finset ι) (level : ι → ℤ) (len : ι → ℕ) (start top : ℤ)
    (W : ∀ z, TwoSidedCohortComb (CohortSize S level len start top z))
    (order : ∀ z, Fin (CohortSize S level len start top z + 1) ≃
      ↥(cohortCombMembers S level len start top z))
    (side : Slot S level len start top → Bool) (q : Slot S level len start top → Site 3)
    (mesh : ℕ) (hMesh : 0 < mesh)
    (hPairLayout : Pairwise fun z u => Disjoint ((W z).physical mesh hMesh).arena ((W u).physical mesh hMesh).arena)
    (B : HalfOpenLatticeBox 3) (R G : ↥S → HalfOpenLatticeBox 3)
    (stationaryBoxes : σ → HalfOpenLatticeBox 3) (stationaryActual : σ → Finset (Site 3)) :
    let own := eventOwner S level len start top
    let layout := commonTwoSidedCohortLayout S level len start top W order side mesh hMesh hPairLayout
    let L := twoSidedCohortLayout S level len start top W order side mesh hMesh
    let stationary := Finset.univ.biUnion stationaryActual
    let tube (t : Slot S level len start top) := nativeWideLeadTube (R (own t)) mesh (q t) (side t) false
    let lead (t : Slot S level len start top) := nativeWideLeadTube (R (own t)) mesh (q t) (side t) true
    let late (z : Cut S level len start top) := (L z).innerNetwork ∪
      Finset.univ.biUnion (fun t : CohortNative z => (lead t.val).finsetCells)
    layout.arena ⊆ B.finsetCells →
    (∀ v, Disjoint layout.arena (paletteHalo (R v) 1).finsetCells) →
    (∀ p, Disjoint layout.arena (paletteHalo (stationaryBoxes p) 1).finsetCells) →
    (∀ v, (R v).IsNestedIn (G v)) → (∀ v, (G v).IsNestedIn B) →
    (Pairwise fun v w => (G v).SeparatedBy (G w) 1) →
    (∀ t, (tube t).IsNestedIn (G (own t))) →
    (∀ t, Disjoint layout.arena (tube t).finsetCells) →
    (∀ t p, Disjoint (tube t).cells (stationaryBoxes p).cells) →
    (Pairwise fun t u => Disjoint (tube t).finsetCells (tube u).finsetCells) →
    (∀ t, (mesh : ℤ) ≤ (nativeWideLeadEnds (R (own t)) mesh (q t) (side t)).2 -
      (nativeWideLeadEnds (R (own t)) mesh (q t) (side t)).1) →
    (∀ p, stationaryActual p ⊆ (stationaryBoxes p).finsetCells) →
    (∀ v p, (R v).SeparatedBy (stationaryBoxes p) 1) →
    (∀ v, Disjoint (R v).finsetCells stationary) ∧
    (∀ z, late z ⊆ B.finsetCells \ stationary) ∧
    (∀ z v, Disjoint (late z) (R v).finsetCells) ∧
    Pairwise fun z w => Disjoint (late z) (late w) := by
  classical
  intro own layout L stationary tube lead late hA hRHalo hSHalo hRG hGB hGPair hTube hTLayout hTStat hTPair hLength hStat hRS
  have hLocalPair := twoSidedCohortLayout_pairwise S level len start top W order side mesh hMesh hPairLayout
  have hLocal (z : Cut S level len start top) : (L z).arena ⊆ layout.arena := by
    intro x hx
    have he := ProtectedNetworkLayout.sigmaFamily_arena L hLocalPair
    change layout.arena = _ at he
    rw [he]
    exact Finset.mem_biUnion.mpr ⟨z, Finset.mem_univ _, hx⟩
  have hRegStat : Disjoint layout.arena stationary := by
    apply Finset.disjoint_left.mpr
    intro x hx hs
    obtain ⟨p, _, hp⟩ := Finset.mem_biUnion.mp hs
    exact Finset.disjoint_left.mp (hSHalo p) hx (finiteCells_subset_paletteHalo (hStat p hp))
  have hTStat' (t : Slot S level len start top) : Disjoint (tube t).finsetCells stationary := by
    apply Finset.disjoint_left.mpr
    intro x hx hs
    obtain ⟨p, _, hp⟩ := Finset.mem_biUnion.mp hs
    exact Set.disjoint_left.mp (hTStat t p)
      (((tube t).mem_finsetCells_iff x).mp hx) (((stationaryBoxes p).mem_finsetCells_iff x).mp (hStat p hp))
  have hRStat (v : ↥S) : Disjoint (R v).finsetCells stationary := by
    apply Finset.disjoint_left.mpr
    intro x hx hs
    obtain ⟨p, _, hp⟩ := Finset.mem_biUnion.mp hs
    exact Finset.disjoint_left.mp ((hRS v p).disjoint_finsetCells (by norm_num)) hx (hStat p hp)
  have hTR (t : Slot S level len start top) (v : ↥S) : Disjoint (tube t).finsetCells (R v).finsetCells := by
    by_cases he : own t = v
    · subst v
      apply Finset.disjoint_left.mpr
      intro x hx hr
      exact Set.disjoint_left.mp (nativeWideLead_disjoint_ownNodes (R (own t)) mesh (q t) (side t)).1
        (((tube t).mem_finsetCells_iff x).mp hx) (((R (own t)).mem_finsetCells_iff x).mp hr)
    · exact ((hGPair he).disjoint_finsetCells (by norm_num)).mono
        ((hTube t).finsetCells_subset) ((hRG v).finsetCells_subset)
  refine ⟨hRStat, actualEventLateRegions_geometry S level len start top W order side mesh hMesh B R q stationary
    (fun z => Finset.subset_sdiff.mpr ⟨(hLocal z).trans hA, hRegStat.mono_left (hLocal z)⟩)
    (fun z v => (hRHalo v).mono (hLocal z) finiteCells_subset_paletteHalo) hLocalPair
    (fun t => Finset.subset_sdiff.mpr ⟨(hTube t).finsetCells_subset.trans (hGB _).finsetCells_subset, hTStat' t⟩)
    hTR (fun z t => (hTLayout t).mono_left (hLocal z)) hTPair hLength⟩

end ContinuousRectangleTilings.LiteralCohortTags

