import Theorems.RectangleTilingsGuardedProjectedEventExterior
import Theorems.RectangleTilingsStoredArrayRoomRestore

/-! Charge and positive restoration for entire held rooms in a later event atlas. -/
set_option autoImplicit false
set_option maxHeartbeats 3800000
noncomputable section

namespace ContinuousRectangleTilings

/-- Remove whole protected old rooms before filling the large atlas.
The extra deleted cells already have a positive local tiling, so the
actual literal exterior charge suffices to solve the coarse exterior. -/
theorem FiniteRegionTiling.fillAroundStoredArrayRooms
    {Q : Finset (Box 3)} {κ : Type} (I : Finset κ)
    (V U : κ → Finset (Site 3)) (base excluded : Finset (Site 3))
    (hV : (I : Set κ).PairwiseDisjoint V)
    (hFit : ∀ p ∈ I, V p ⊆ base \ excluded)
    (hU : ∀ p ∈ I, U p ⊆ V p)
    (hInterior : ∀ p ∈ I, FiniteRegionTiling Q (V p \ U p))
    (hFill : finiteRegionCharge Q (base \ (excluded ∪ I.biUnion V)) = 0 →
      FiniteRegionTiling Q (base \ (excluded ∪ I.biUnion V))) :
    finiteRegionCharge Q (base \ (excluded ∪ I.biUnion U)) = 0 →
      FiniteRegionTiling Q (base \ (excluded ∪ I.biUnion U)) := by
  classical
  intro hZero
  let patch := I.biUnion fun p => V p \ U p
  have hTile : FiniteRegionTiling Q patch := by
    apply FiniteRegionTiling.biUnion
    · intro p hp q hq hn
      exact (hV hp hq hn).mono Finset.sdiff_subset Finset.sdiff_subset
    · exact hInterior
  have hPatch : patch ⊆ base \ (excluded ∪ I.biUnion U) := by
    intro x hx
    obtain ⟨p, hp, hw⟩ := Finset.mem_biUnion.mp hx
    obtain ⟨hVx, hUx⟩ := Finset.mem_sdiff.mp hw
    obtain ⟨hB, hEx⟩ := Finset.mem_sdiff.mp (hFit p hp hVx)
    refine Finset.mem_sdiff.mpr ⟨hB, ?_⟩
    intro hu
    rcases Finset.mem_union.mp hu with he | he
    · exact hEx he
    · obtain ⟨q, hq, hu⟩ := Finset.mem_biUnion.mp he
      by_cases h : p = q
      · subst q
        exact hUx hu
      · exact Finset.disjoint_left.mp (hV hp hq h) hVx (hU q hq hu)
  have hE : base \ (excluded ∪ I.biUnion V) = (base \ (excluded ∪ I.biUnion U)) \ patch := by
    ext x
    constructor
    · intro hx
      obtain ⟨hb, he⟩ := Finset.mem_sdiff.mp hx
      have ha : x ∈ base \ (excluded ∪ I.biUnion U) := by
        refine Finset.mem_sdiff.mpr ⟨hb, ?_⟩
        intro hu
        apply he
        rcases Finset.mem_union.mp hu with h | h
        · exact Finset.mem_union_left _ h
        · obtain ⟨p, hp, hu⟩ := Finset.mem_biUnion.mp h
          exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨p, hp, hU p hp hu⟩)
      refine Finset.mem_sdiff.mpr ⟨ha, ?_⟩
      intro hw
      obtain ⟨p, hp, hpw⟩ := Finset.mem_biUnion.mp hw
      exact he (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨p, hp, (Finset.mem_sdiff.mp hpw).1⟩))
    · intro hx
      obtain ⟨ha, hp⟩ := Finset.mem_sdiff.mp hx
      obtain ⟨hb, hu⟩ := Finset.mem_sdiff.mp ha
      refine Finset.mem_sdiff.mpr ⟨hb, ?_⟩
      intro hv
      rcases Finset.mem_union.mp hv with he | he
      · exact hu (Finset.mem_union_left _ he)
      · obtain ⟨p, hm, hVx⟩ := Finset.mem_biUnion.mp he
        have hNo : x ∉ U p :=
          fun hh => hu (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨p, hm, hh⟩))
        exact hp (Finset.mem_biUnion.mpr ⟨p, hm, Finset.mem_sdiff.mpr ⟨hVx, hNo⟩⟩)
  have hLarge : finiteRegionCharge Q (base \ (excluded ∪ I.biUnion V)) = 0 := by
    rw [hE, finiteRegionCharge_sdiff_of_subset _ _ _ hPatch, hZero, hTile.charge_eq_zero, sub_zero]
  exact FiniteRegionTiling.restoreStoredArrayRoomInteriors I V U base excluded hV hFit hU hInterior (hFill hLarge)

end ContinuousRectangleTilings

