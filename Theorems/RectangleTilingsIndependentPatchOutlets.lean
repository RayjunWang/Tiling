import Theorems.RectangleTilingsRefineStageReserves
import Theorems.RectangleTilingsPositiveAnnulus

/-! Join bounded local outlets through a large receiving component. -/

set_option autoImplicit false
set_option maxHeartbeats 1900000
noncomputable section

namespace ContinuousRectangleTilings

/-- The packet at an individual patch has only that patch's charge.
The bulk receiver balances all opposite fragments collectively, so
nothing requires an aperture carrying a count-dependent sum. -/
theorem finiteRegionTiling_of_independentPatchOutlets
    {d : ℕ} {P : Finset (Box d)} {ι : Type*} (I : Finset ι) (patch packet : ι → Finset (Site d))
    (bulk : Finset (Site d))
    (hPatchPair : (I : Set ι).PairwiseDisjoint patch)
    (hBulk : ∀ p ∈ I, Disjoint bulk (patch p))
    (hPorts : (I : Set ι).PairwiseDisjoint packet)
    (hFits : ∀ p ∈ I, packet p ⊆ patch p ∪ bulk)
    (hPatch : ∀ p ∈ I, FiniteRegionTiling P (patch p \ packet p))
    (hPacket : ∀ p ∈ I, FiniteRegionTiling P (packet p))
    (hClip : ∀ p ∈ I, finiteRegionCharge P (bulk ∩ packet p) = -finiteRegionCharge P (patch p))
    (hZone : finiteRegionCharge P (bulk ∪ I.biUnion patch) = 0) :
    let inside := I.biUnion fun p => bulk ∩ packet p
    (finiteRegionCharge P (bulk \ inside) = 0 → FiniteRegionTiling P (bulk \ inside)) →
    FiniteRegionTiling P (bulk ∪ I.biUnion patch) := by
  intro inside fill
  let outside := I.biUnion patch
  let all := outside ∪ bulk
  let ports := I.biUnion packet
  let cells := I.biUnion (fun p => patch p \ packet p)
  have hDisj : Disjoint bulk outside := by
    apply Finset.disjoint_left.mpr
    intro u hb hu
    obtain ⟨p, hp, hu⟩ := Finset.mem_biUnion.mp hu
    exact Finset.disjoint_left.mp (hBulk p hp) hb hu
  have hSub : inside ⊆ bulk := Finset.biUnion_subset.mpr (fun _ _ => Finset.inter_subset_left)
  have hCharge' (F : ι → Finset (Site d)) (hF : (I : Set ι).PairwiseDisjoint F) :
      finiteRegionCharge P (I.biUnion F) = ∑ p ∈ I, finiteRegionCharge P (F p) := by
    unfold finiteRegionCharge
    exact Finset.sum_biUnion hF
  have hCZ : finiteRegionCharge P inside = -finiteRegionCharge P outside := by
    have hId : ∀ p ∈ I,
        finiteRegionCharge P (bulk ∩ packet p) = -finiteRegionCharge P (patch p) := hClip
    have hPair : (I : Set ι).PairwiseDisjoint fun p => bulk ∩ packet p := by
      intro p hp q hq he
      exact (hPorts hp hq he).mono Finset.inter_subset_right Finset.inter_subset_right
    change finiteRegionCharge P (I.biUnion fun p => bulk ∩ packet p) = -finiteRegionCharge P (I.biUnion patch)
    rw [hCharge' _ hPair, hCharge' _ hPatchPair, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl hId
  have hBulkZero : finiteRegionCharge P (bulk \ inside) = 0 := by
    rw [finiteRegionCharge_union _ _ _ hDisj] at hZone
    rw [finiteRegionCharge_sdiff_of_subset _ _ _ hSub, hCZ, sub_neg_eq_add, hZone]
  have hCut : cells ∪ (bulk \ inside) = all \ ports := by
    ext u
    simp only [cells, all, outside, ports, inside, Finset.mem_biUnion, Finset.mem_sdiff, Finset.mem_union,
      Finset.mem_inter]
    constructor
    · rintro (⟨p, hp, hu, hn⟩ | ⟨hb, hn⟩)
      · refine ⟨Or.inl ⟨p, hp, hu⟩, ?_⟩
        rintro ⟨q, hq, hqU⟩
        by_cases he : p = q
        · exact hn (he.symm ▸ hqU)
        · rcases Finset.mem_union.mp (hFits q hq hqU) with h | h
          · exact Finset.disjoint_left.mp (hPatchPair hp hq he) hu h
          · exact Finset.disjoint_left.mp (hBulk p hp) h hu
      · exact ⟨Or.inr hb, fun ⟨p, hp, hp'⟩ => hn ⟨p, hp, hb, hp'⟩⟩
    · rintro ⟨(⟨p, hp, hu⟩ | hb), hn⟩
      · exact Or.inl ⟨p, hp, hu, fun hv => hn ⟨p, hp, hv⟩⟩
      · exact Or.inr ⟨hb, fun ⟨p, hp, _, hv⟩ => hn ⟨p, hp, hv⟩⟩
  have hCB : Disjoint cells (bulk \ inside) := by
    apply Finset.disjoint_left.mpr
    intro u hc hb
    obtain ⟨p, hp, hu⟩ := Finset.mem_biUnion.mp hc
    exact Finset.disjoint_left.mp (hBulk p hp) (Finset.mem_sdiff.mp hb).1 (Finset.mem_sdiff.mp hu).1
  have hTiles : FiniteRegionTiling P cells := by
    apply FiniteRegionTiling.biUnion
    · intro p hp q hq he
      exact (hPatchPair hp hq he).mono Finset.sdiff_subset Finset.sdiff_subset
    · exact hPatch
  have hFill : FiniteRegionTiling P (all \ ports) := hCut ▸ hTiles.union (fill hBulkZero) hCB
  have hPortSub : ports ⊆ all := by
    apply Finset.biUnion_subset.mpr
    intro p hp
    exact (hFits p hp).trans (Finset.union_subset
      (fun u hu => Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨p, hp, hu⟩)) Finset.subset_union_right)
  have hPortTile : FiniteRegionTiling P ports := FiniteRegionTiling.biUnion I packet hPorts hPacket
  have hJoin := hFill.union hPortTile Finset.sdiff_disjoint
  rw [Finset.sdiff_union_of_subset hPortSub] at hJoin
  simpa only [all, outside, Finset.union_comm] using hJoin

end ContinuousRectangleTilings

