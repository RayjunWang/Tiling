import Theorems.RectangleTilingsCompileGuardedHeldEvent

/-! Collect the actual numerical and physical atlas data from the selected guarded cohort combs. -/
set_option autoImplicit false
set_option maxHeartbeats 4200000
noncomputable section

namespace ContinuousRectangleTilings.LiteralCohortTags

open RectilinearNetworkSkeleton PrivateCohortComb

theorem actualTwoSidedEventAtlas_readback {ι σ : Type} [Fintype σ]
    (S : Finset ι) (level : ι → ℤ) (len : ι → ℕ) (start top : ℤ)
    (B grid : HalfOpenLatticeBox 3) (T fat : ℕ) (hT : 0 < T)
    (W : ∀ z, TwoSidedCohortComb (CohortSize S level len start top z))
    (order : ∀ z, Fin (CohortSize S level len start top z + 1) ≃
      ↥(cohortCombMembers S level len start top z))
    (q : Slot S level len start top → Site 3) (side : Slot S level len start top → Bool)
    (array : Cut S level len start top → Site 3)
    (raw : ↥S → HalfOpenLatticeBox 3) (rawGuard : ℕ) (stationary : σ → HalfOpenLatticeBox 3)
    (hPair : Pairwise fun z u => Disjoint ((W z).physical T hT).arena ((W u).physical T hT).arena) :
    let e := cohortRoutingAxes
    let L := commonTwoSidedCohortLayout S level len start top W order side T hT hPair
    let own := eventOwner S level len start top
    let tube (t : Slot S level len start top) := nativeWideLeadTube (raw (own t)) T (q t) (side t) false
    let I := (Finset.univ : Finset ↥S).disjSum (Finset.univ : Finset σ)
    let boxes : ↥S ⊕ σ → HalfOpenLatticeBox 3 :=
      Sum.elim (fun v => paletteHalo (raw v) (rawGuard + 1)) (fun p => paletteHalo (stationary p) 1)
    (∀ z j, (W z).roomSite (terminal j) = reindexSite e ((order z j).val.elim q array)) →
    (∀ j, (B.reindex e).lower j + (fat : ℤ) ≤ grid.lower j * gridPitch T ∧
      grid.upper j * gridPitch T + (fat : ℤ) ≤ (B.reindex e).upper j) →
    (∀ z, ((W z).physical T hT).arena ⊆
      (stretchedLatticeBox (fun _ t => t * gridPitch T) grid).finsetCells) →
    (∀ z, Disjoint ((W z).physical T hT).arena
      (I.biUnion fun p => ((boxes p).reindex e).finsetCells)) →
    (∀ z t, Disjoint ((W z).physical T hT).arena ((tube t).reindex e).finsetCells) →
    (L.arena ⊆ (⟨fun j => B.lower j + (fat : ℤ), fun j => B.upper j - (fat : ℤ)⟩ :
        HalfOpenLatticeBox 3).finsetCells) ∧
    (∀ v j, ((T : ℤ) ∣ (L.room v).lower j) ∧ ((T : ℤ) ∣ (L.room v).upper j) ∧
      ((T : ℤ) ∣ (L.roomCore v).lower j) ∧ ((T : ℤ) ∣ (L.roomCore v).upper j)) ∧
    (∀ t j, ((T : ℤ) ∣ (L.corridorCore t).lower j) ∧ ((T : ℤ) ∣ (L.corridorCore t).upper j)) ∧
    (∀ p, Disjoint L.arena (paletteHalo (raw p) (rawGuard + 1)).finsetCells) ∧
    (∀ p, Disjoint L.arena (paletteHalo (stationary p) 1).finsetCells) ∧
    (Pairwise fun v u => (L.room v).SeparatedBy (L.room u) (T : ℤ)) ∧
    (∀ t, let v := cohortNativeRoom S level len start top order t
      L.room v = placedGridRoom T (q t) ∧ L.roomCore v = placedGridCore T (q t) ∧
        annularArmIndex 2 (side t) ∈ L.arms v) ∧
    (∀ z, L.roomCore (cohortOutputRoom S level len start top order z) = placedGridCore T (array z)) ∧
    ∀ t, Disjoint L.arena (tube t).finsetCells := by
  classical
  intro e L own tube I boxes hRead hGrid hFit hAvoid hTube
  obtain ⟨hRoom, hCorr⟩ := commonTwoSidedCohortLayout_meshEndpoints W order side T hT hPair
  have hBox (p : ↥S ⊕ σ) (hp : p ∈ I) : Disjoint L.arena (boxes p).finsetCells :=
    commonTwoSidedCohortLayout_avoids W order side T hT hPair (boxes p)
      (fun z => (hAvoid z).mono_right (fun x hx => Finset.mem_biUnion.mpr ⟨p, hp, hx⟩))
  refine ⟨commonTwoSidedCohortLayout_within W order side T fat hT hPair B grid hGrid hFit,
    hRoom, fun t j => (hCorr t j).2.2, ?_, ?_,
    commonTwoSidedCohortLayout_rooms_separated W order side T hT hPair,
    commonTwoSidedCohortLayout_nativeRoom hRead T hT hPair,
    (fun z => (commonTwoSidedCohortLayout_outputRoom hRead T hT hPair z).2), ?_⟩
  · intro p
    exact hBox (.inl p) (Finset.inl_mem_disjSum.mpr (Finset.mem_univ _))
  · intro p
    exact hBox (.inr p) (Finset.inr_mem_disjSum.mpr (Finset.mem_univ _))
  · intro t
    exact commonTwoSidedCohortLayout_avoids W order side T hT hPair (tube t) (fun z => hTube z t)

end ContinuousRectangleTilings.LiteralCohortTags

