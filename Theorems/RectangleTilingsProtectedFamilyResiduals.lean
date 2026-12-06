import Theorems.RectangleTilingsProtectedFamilyOwnerWindows

/-!
# Literal directional residuals of selected protected families

The finite owner window is indexed by actual source anchors and actual
selected packets. Its uniform carrier count follows from regulated packing.
Complete source owner vectors, rather than independent charge fragments,
give the residual charge identity.
-/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

open scoped BigOperators Topology Classical

section

variable {nearFactor gap A R window extent pitch clearance : ℕ}
    {P : Finset (Box 4)} {movie : Fin 4}
    (F : RegulatedFaceFamily 4 nearFactor gap)
    (family : FreeBinaryShift 4 → Site 4 → RelativeProtectedPacketFamily P movie window extent pitch clearance)

abbrev PositiveFamilyOwnerPacketIndex (x : FreeBinaryShift 4) (owner : Site 4) :=
  Σ p : ↥(positiveFamilyOwnerSources F family R x owner), ↥(family x p.val).packets

def positiveFamilyOwnerPacket
    (hwindow : window ≤ R * F.scale)
    (hreal : ∀ x p U, U ∈ (family x p).packets → ∀ i,
      p i + U.center i ∈ actualEndpointLevels F x A p i)
    (x : FreeBinaryShift 4) (owner : Site 4)
    (r : PositiveFamilyOwnerPacketIndex F family (R := R) x owner) :
    ActualProtectedPositivePacket F x P A R extent pitch clearance r.1.val r.2.val.slot r.2.val.kind :=
  r.2.val.atAnchor F x r.1.val hwindow (hreal x r.1.val r.2.val r.2.property)

theorem positiveFamilyOwnerPacket_count_le
    (hwindow : window ≤ R * F.scale)
    (hreal : ∀ x p U, U ∈ (family x p).packets → ∀ i,
      p i + U.center i ∈ actualEndpointLevels F x A p i)
    (hcanonical : ∀ x p, (family x p).packets.Nonempty → (F.boxAt x p).lower = p)
    (B : ℕ) (hcount : ∀ x p, (family x p).carrierCount ≤ B)
    (x : FreeBinaryShift 4) (owner : Site 4) :
    (∑ r : PositiveFamilyOwnerPacketIndex F family (R := R) x owner,
      (positiveFamilyOwnerPacket F family hwindow hreal x owner r).packet.count) ≤
      actualCoarseChartBound 4 (R + 3) * B := by
  rw [Fintype.sum_sigma]
  change (∑ p : ↥(positiveFamilyOwnerSources F family R x owner),
    ∑ U : ↥(family x p.val).packets, U.val.geometry.count) ≤ _
  have hs : (∑ p : ↥(positiveFamilyOwnerSources F family R x owner),
      ∑ U : ↥(family x p.val).packets, U.val.geometry.count) =
      ∑ p ∈ positiveFamilyOwnerSources F family R x owner, (family x p).carrierCount := by
    trans ∑ p : ↥(positiveFamilyOwnerSources F family R x owner), (family x p.val).carrierCount
    · apply Finset.sum_congr rfl
      intro p _
      exact Finset.sum_coe_sort (family x p.val).packets (fun U => U.geometry.count)
    · exact Finset.sum_coe_sort (positiveFamilyOwnerSources F family R x owner)
        (fun p => (family x p).carrierCount)
  rw [hs]
  exact positiveFamilyOwnerSources_carrierCount_le F family hcanonical B hcount R x owner

theorem positiveFamilyOwnerPacket_union
    (hwindow : window ≤ R * F.scale)
    (hreal : ∀ x p U, U ∈ (family x p).packets → ∀ i,
      p i + U.center i ∈ actualEndpointLevels F x A p i)
    (x : FreeBinaryShift 4) (owner : Site 4) :
    (Finset.univ : Finset (PositiveFamilyOwnerPacketIndex F family (R := R) x owner)).biUnion
      (fun r => (positiveFamilyOwnerPacket F family hwindow hreal x owner r).region) =
        positiveFamilyOwnerUnion F family R x owner := by
  ext z
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and,
    positiveFamilyOwnerPacket, RelativeProtectedPacket.atAnchor_region,
    positiveFamilyOwnerUnion, RelativeProtectedPacketFamily.atAnchor_region]
  constructor
  · rintro ⟨⟨p, U⟩, hz⟩
    exact ⟨p.val, p.property, U.val, U.property, hz⟩
  · rintro ⟨p, hp, U, hU, hz⟩
    exact ⟨⟨⟨p, hp⟩, ⟨U, hU⟩⟩, hz⟩

theorem RelativeProtectedPacketFamily.atAnchor_disjoint
    (T : RelativeProtectedPacketFamily P movie window extent pitch clearance) (p : Site 4) :
    (↑T.packets : Set (RelativeProtectedPacket P movie window extent pitch clearance)).PairwiseDisjoint
      (fun U => U.positiveRegion.atAnchor p) := by
  intro U hU V hV hne
  apply Finset.disjoint_left.mpr
  intro z hzU hzV
  obtain ⟨u, hu, heu⟩ := Finset.mem_image.mp hzU
  obtain ⟨v, hv, hev⟩ := Finset.mem_image.mp hzV
  have huv : u = v := add_left_cancel (heu.trans hev.symm)
  exact Finset.disjoint_left.mp (T.disjoint hU hV hne) hu (huv.symm ▸ hv)

theorem RelativeProtectedPacketFamily.atAnchor_vector
    (T : RelativeProtectedPacketFamily P movie window extent pitch clearance)
    (x : FreeBinaryShift 4) (p : Site 4) (H : HalfOpenLatticeBox 4) :
    actualCarrierVector F x P (T.positiveRegion.atAnchor p) H =
      ∑ U ∈ T.packets, actualCarrierVector F x P (U.positiveRegion.atAnchor p) H := by
  rw [T.atAnchor_region]
  exact actualCarrierVector_biUnion F x P T.packets _ (T.atAnchor_disjoint p) H

theorem positiveFamilyOwnerPacket_vector
    (hwindow : window ≤ R * F.scale)
    (hreal : ∀ x p U, U ∈ (family x p).packets → ∀ i,
      p i + U.center i ∈ actualEndpointLevels F x A p i)
    (x : FreeBinaryShift 4) (owner : Site 4) :
    (∑ r : PositiveFamilyOwnerPacketIndex F family (R := R) x owner,
      actualCarrierVector F x P (positiveFamilyOwnerPacket F family hwindow hreal x owner r).region
        (F.boxAt x owner)) =
    ∑ p ∈ positiveFamilyOwnerSources F family R x owner,
      actualCarrierVector F x P ((family x p).positiveRegion.atAnchor p) (F.boxAt x owner) := by
  rw [Fintype.sum_sigma]
  simp only [positiveFamilyOwnerPacket, RelativeProtectedPacket.atAnchor_region]
  trans ∑ p : ↥(positiveFamilyOwnerSources F family R x owner),
      actualCarrierVector F x P ((family x p.val).positiveRegion.atAnchor p.val) (F.boxAt x owner)
  · apply Finset.sum_congr rfl
    intro p _
    exact (Finset.sum_coe_sort (family x p.val).packets
      (fun U => actualCarrierVector F x P (U.positiveRegion.atAnchor p.val) (F.boxAt x owner))).trans
      ((family x p.val).atAnchor_vector F x p.val (F.boxAt x owner)).symm
  · exact Finset.sum_coe_sort (positiveFamilyOwnerSources F family R x owner)
      (fun p => actualCarrierVector F x P ((family x p).positiveRegion.atAnchor p) (F.boxAt x owner))

theorem exists_directionalResidualCertificate_of_protected_family
    {M g0 B0 G B : ℕ}
    (hwindow : window ≤ R * F.scale)
    (hreal : ∀ x p U, U ∈ (family x p).packets → ∀ i,
      p i + U.center i ∈ actualEndpointLevels F x A p i)
    (hcanonical : ∀ x p, (family x p).packets.Nonempty → (F.boxAt x p).lower = p)
    (hcount : ∀ x p, (family x p).carrierCount ≤ B)
    (x : FreeBinaryShift 4) (owner : Site 4)
    (hadmissible : ∀ r ∈ activePacketOwnerFragments
        (positiveFamilyOwnerPacket F family hwindow hreal x owner) owner,
      DirectionalHoleAdmissible (F.boxAt x owner)
        (packetOwnerFragment (positiveFamilyOwnerPacket F family hwindow hreal x owner) owner r)
        movie M g0 B0 G (r.1.2.val.hole_kind r.2))
    (hsep : (activePacketOwnerFragments (positiveFamilyOwnerPacket F family hwindow hreal x owner) owner :
        Set (PacketCarrierIndex (positiveFamilyOwnerPacket F family hwindow hreal x owner))).Pairwise
      (fun r s =>
        (packetOwnerFragment (positiveFamilyOwnerPacket F family hwindow hreal x owner) owner r).SeparatedBy
        (packetOwnerFragment (positiveFamilyOwnerPacket F family hwindow hreal x owner) owner s) (G : ℤ)))
    (hvector : (∑ p ∈ positiveFamilyOwnerSources F family R x owner,
      actualCarrierVector F x P ((family x p).positiveRegion.atAnchor p) (F.boxAt x owner)) =
        finiteRegionCharge P (F.boxAt x owner).finsetCells) :
    Nonempty (DirectionalResidualCertificate P M movie g0 (actualCoarseChartBound 4 (R + 3) * B) B0 G
      (F.boxAt x owner) ((F.boxAt x owner).finsetCells \ positiveFamilyOwnerUnion F family R x owner)) := by
  have hcert := exists_directionalResidualCertificate_of_actual_packets
    (positiveFamilyOwnerPacket F family hwindow hreal x owner) M movie g0
    (actualCoarseChartBound 4 (R + 3) * B) B0 G owner (fun r => r.1.2.val.hole_kind r.2)
    (positiveFamilyOwnerPacket_count_le F family hwindow hreal hcanonical B hcount x owner)
    hadmissible hsep ((positiveFamilyOwnerPacket_vector F family hwindow hreal x owner).trans hvector)
  rwa [positiveFamilyOwnerPacket_union F family hwindow hreal x owner] at hcert

end

end ContinuousRectangleTilings
