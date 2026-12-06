import Theorems.RectangleTilingsActualCompactSourceBounds

/-!
# Literal residual balance and actual finite owner neighborhoods

Only requests in the proved finite geometric owner window can contribute
to an owner. Equality of their exact owner-vector sum with the original
owner charge leaves zero charge in the literal uncovered region.
-/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

open scoped BigOperators Classical

theorem actual_packet_owner_vector_zero_outside_window
    {nearFactor gap A R extent pitch clearance slot : ℕ}
    {F : RegulatedFaceFamily 4 nearFactor gap} {x : FreeBinaryShift 4} {P : Finset (Box 4)}
    {anchor reference : Site 4} {kind : CoreRodPaletteKind}
    (T : ActualProtectedPositivePacket F x P A R extent pitch clearance anchor slot kind)
    (hfar : ¬ CoordinateDistLE ((R + 3) * F.scale) anchor reference) :
    actualCarrierVector F x P T.region (F.boxAt x reference) = 0 := by
  apply actualCarrierVector_eq_zero_outside
  intro hm
  obtain ⟨z, hz, he⟩ := Finset.mem_image.mp hm
  have hzOwner : z ∈ (F.boxAt x reference).cells := by
    rw [← he]
    exact F.boxAt_contains x z
  exact hfar (actual_packet_anchor_near_owner T hz hzOwner)

theorem actual_owner_requestChart_card_le_radius {d nearFactor gap A : ℕ}
    {κ : Type*} [LinearOrder κ] (F : RegulatedFaceFamily d nearFactor gap)
    (x : FreeBinaryShift d) (requests : Site d → Finset κ) (K : ℕ)
    (hcanonical : ∀ p, (requests p).Nonempty → (F.boxAt x p).lower = p)
    (hcount : ∀ p, (requests p).card ≤ K) (center : Site d) :
    (requestChart requests (A * F.scale) center).card ≤ actualCoarseChartBound d A * K := by
  let S := (latticeCube d (A * F.scale)).filter (fun z => (requests (center + z)).Nonempty)
  have hScard : S.card ≤ actualCoarseChartBound d A := by
    have hc := Finset.card_le_card_of_injOn (fun z => F.boxAt x (center + z))
      (s := S) (t := nearbyAssignedBoxes F x A center) (by
        intro z hz
        have hz' := (Finset.mem_filter.mp hz).1
        apply nearbyAssignedBoxes_mem F x A center (center + z)
        intro i
        simpa only [Pi.add_apply, add_sub_cancel_left] using (mem_latticeCube z).mp hz' i) (by
        intro z hz w hw he
        have hz' := hcanonical (center + z) (Finset.mem_filter.mp hz).2
        have hw' := hcanonical (center + w) (Finset.mem_filter.mp hw).2
        exact add_left_cancel (hz'.symm.trans ((congrArg HalfOpenLatticeBox.lower he).trans hw')))
    exact hc.trans (nearbyAssignedBoxes_card_le F x A center)
  calc
    (requestChart requests (A * F.scale) center).card ≤
        ∑ z ∈ latticeCube d (A * F.scale), (requests (center + z)).card := by
      unfold requestChart
      have hc : ((latticeCube d (A * F.scale)).biUnion (fun z => (requests (center + z)).map
          ⟨fun k => (z, k), fun _ _ h => congrArg Prod.snd h⟩)).card ≤
          ∑ z ∈ latticeCube d (A * F.scale), ((requests (center + z)).map
            ⟨fun k => (z, k), fun _ _ h => congrArg Prod.snd h⟩).card := Finset.card_biUnion_le
      simpa only [Finset.card_map] using hc
    _ = ∑ z ∈ S, (requests (center + z)).card := by
      symm
      exact Finset.sum_filter_of_ne (fun z _ hne => Finset.card_pos.mp (Nat.pos_of_ne_zero hne))
    _ ≤ ∑ _z ∈ S, K := Finset.sum_le_sum (fun z _ => hcount (center + z))
    _ = S.card * K := by simp
    _ ≤ _ := Nat.mul_le_mul_right K hScard

theorem actual_owner_residual_charge_zero_of_vector_balance {d nearFactor gap : ℕ}
    (F : RegulatedFaceFamily d nearFactor gap) (x : FreeBinaryShift d) (P : Finset (Box d))
    (covered : Finset (Site d)) (reference : Site d)
    (hbalance : actualCarrierVector F x P covered (F.boxAt x reference) =
      finiteRegionCharge P (runGeometryCells (F.boxAt x reference))) :
    finiteRegionCharge P (runGeometryCells (F.boxAt x reference) \ covered) = 0 := by
  let full := runGeometryCells (F.boxAt x reference)
  let inside := covered ∩ full
  let residual := full \ covered
  have hi : finiteRegionCharge P inside = finiteRegionCharge P full := by
    unfold actualCarrierVector at hbalance
    rw [actualCarrierFragment_eq_inter F x _ ⟨reference, rfl⟩] at hbalance
    exact hbalance
  have hd : Disjoint residual inside := by
    apply Finset.disjoint_left.mpr
    intro z hz₁ hz₂
    exact (Finset.mem_sdiff.mp hz₁).2 (Finset.mem_inter.mp hz₂).1
  have hcover : residual ∪ inside = full := by
    ext z
    simp only [residual, inside, Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter]
    tauto
  have htotal := finiteRegionCharge_union P residual inside hd
  rw [hcover, hi] at htotal
  apply add_right_cancel (b := finiteRegionCharge P full)
  exact htotal.symm.trans (zero_add _).symm

theorem actual_global_positive_palette_union_residual_zero {ι : Type*} [DecidableEq ι]
    {nearFactor gap A R extent slots pitch clearance : ℕ}
    (F : RegulatedFaceFamily 4 nearFactor gap) (x : FreeBinaryShift 4) (P : Finset (Box 4))
    (indices : Finset ι) (anchor : ι → Site 4) (slot : ι → ℕ) (kind : ι → CoreRodPaletteKind)
    (packet : ∀ r, ActualProtectedPositivePacket F x P A R extent pitch clearance (anchor r) (slot r) (kind r))
    (hvalid : ∀ r ∈ indices, (kind r).IsProper) (hslots : ∀ r ∈ indices, slot r < slots)
    (hindices : ∀ r ∈ indices, ∀ s ∈ indices, r ≠ s →
      CoordinateDistLE ((2 * R) * F.scale) (anchor s) (anchor r) → slot r ≠ slot s)
    (hfactor : 2 * A + 2 * R ≤ nearFactor) (hclear : extent ≤ clearance)
    (hbudget : extent + 2 * paletteTubeRadius slots pitch clearance ≤ gap)
    (reference : Site 4)
    (hbalance : (∑ r ∈ indices, actualCarrierVector F x P (packet r).region (F.boxAt x reference)) =
      finiteRegionCharge P (runGeometryCells (F.boxAt x reference))) :
    FiniteRegionTiling P (indices.biUnion (fun r => (packet r).region)) ∧
      finiteRegionCharge P (runGeometryCells (F.boxAt x reference) \
        indices.biUnion (fun r => (packet r).region)) = 0 := by
  obtain ⟨hTile, hVector⟩ := actual_global_positive_palette_union F x P indices anchor slot kind
    packet hvalid hslots hindices hfactor hclear hbudget
  exact ⟨hTile, actual_owner_residual_charge_zero_of_vector_balance F x P _ reference
    ((hVector (F.boxAt x reference)).trans hbalance)⟩

end ContinuousRectangleTilings
