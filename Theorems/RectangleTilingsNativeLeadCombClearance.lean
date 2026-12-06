import Theorems.RectangleTilingsCombLeadDisjointness

/-! Exact coincidence of a late room's registered mouth with its native lead. -/
set_option autoImplicit false
set_option maxHeartbeats 2400000
noncomputable section

namespace ContinuousRectangleTilings

open RectilinearNetworkSkeleton

/-- An actual native lead is disjoint from the whole late regular
comb. Its registered room may touch it through the exact mouth.
The deck excludes the old-zero intervals of the frozen native boxes. -/
theorem PrivateCohortComb.physical_disjoint_nativeWideLead {n : ℕ}
    (W : PrivateCohortComb n) (T : ℕ) (hT : 0 < T)
    (e : Fin 3 ≃ Fin 3) (he₀ : e 0 = 1) (he₁ : e 1 = 2) (he₂ : e 2 = 0)
    {ι : Type} (I : Finset ι) (R : ι → HalfOpenLatticeBox 3) (p : ι) (hp : p ∈ I)
    (q : Site 3) (side : Bool)
    (hFit : (R p).lower 0 ≤ (placedGridRoom T q).lower 0 ∧
      (placedGridRoom T q).upper 0 ≤ (R p).upper 0)
    (hDeck : W.level ∉ blockedCohortMeshLabels I R T 0)
    (hSite : ∀ j, W.label j = q 1 → W.roomSite (PrivateCohortComb.terminal j) = reindexSite e q) :
    Disjoint (W.physical T hT).arena
      ((nativeWideLeadTube (R p) T q side false).reindex e).finsetCells := by
  let lead := (nativeWideLeadTube (R p) T q side false).reindex e
  apply W.physical_disjoint_transverseLead T hT lead (q 1)
  · intro x hx
    apply gridRoom_interval_ediv T hT q 1 (x 0)
    simpa [lead, HalfOpenLatticeBox.reindex, he₀, nativeWideLeadTube, HalfOpenLatticeBox.axisSlab]
      using hx 0
  · intro h
    obtain ⟨u, _, hu⟩ := Finset.mem_biUnion.mp h
    obtain ⟨x, hx, he⟩ := Finset.mem_image.mp hu
    have hx' := Finset.mem_Ico.mp hx
    have hR : (placedGridRoom T q).lower 0 ≤ x ∧ x < (placedGridRoom T q).upper 0 := by
      simpa [lead, HalfOpenLatticeBox.reindex, he₂, nativeWideLeadTube, HalfOpenLatticeBox.axisSlab]
        using hx'
    exact hDeck (he ▸ mem_blockedCohortMeshLabels_of_interval hp
      ⟨hFit.1.trans hR.1, hR.2.trans_le hFit.2⟩)
  · intro j hj
    change lead.upper 1 ≤ (placedGridRoom T (W.roomSite (PrivateCohortComb.terminal j))).lower 1 ∨
      (placedGridRoom T (W.roomSite (PrivateCohortComb.terminal j))).upper 1 ≤ lead.lower 1
    rw [hSite j hj]
    have hRoom : placedGridRoom T (reindexSite e q) = (placedGridRoom T q).reindex e := rfl
    rw [hRoom]
    change (nativeWideLeadTube (R p) T q side false).upper (e 1) ≤ (placedGridRoom T q).lower (e 1) ∨
      (placedGridRoom T q).upper (e 1) ≤ (nativeWideLeadTube (R p) T q side false).lower (e 1)
    rw [he₁]
    cases side
    · left
      simp [nativeWideLeadTube, nativeWideLeadEnds, HalfOpenLatticeBox.axisSlab]
    · right
      simp [nativeWideLeadTube, nativeWideLeadEnds, HalfOpenLatticeBox.axisSlab]

end ContinuousRectangleTilings
