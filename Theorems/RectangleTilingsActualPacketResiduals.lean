import Theorems.RectangleTilingsFiniteDirectionalResiduals

/-!
# Actual finite packet overlays give literal directional residuals

The hole labels are the real packet/carrier labels whose actual owner
intersection is nonempty. Their charge sum is the original packet owner
vector. Fixed carrier-count bounds reindex them into `Fin K` while the
residual remains the literal complement of the positive packet overlay.
-/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

open scoped BigOperators Classical

section

variable {nearFactor gap A R extent pitch clearance : ℕ}
    {F : RegulatedFaceFamily 4 nearFactor gap} {x : FreeBinaryShift 4} {P : Finset (Box 4)}
    {α : Type*} [Fintype α] {anchor : α → Site 4} {slot : α → ℕ} {kind : α → CoreRodPaletteKind}
    (packet : ∀ a, ActualProtectedPositivePacket F x P A R extent pitch clearance (anchor a) (slot a) (kind a))

abbrev PacketCarrierIndex := Σ a : α, Fin (packet a).packet.count

def packetOwnerFragment (owner : Site 4) (r : PacketCarrierIndex packet) : HalfOpenLatticeBox 4 :=
  literalBoxIntersection ((packet r.1).packet.box r.2) (F.boxAt x owner)

def activePacketOwnerFragments (owner : Site 4) : Finset (PacketCarrierIndex packet) :=
  Finset.univ.filter (fun r => (packetOwnerFragment packet owner r).finsetCells.Nonempty)

omit [Fintype α] in
theorem ActualProtectedPositivePacket.owner_vector_eq_carrier_fragments
    {a : α}
    (T : ActualProtectedPositivePacket F x P A R extent pitch clearance (anchor a) (slot a) (kind a))
    (owner : Site 4) :
    actualCarrierVector F x P T.region (F.boxAt x owner) =
      ∑ k : Fin T.packet.count, finiteRegionCharge P
        (literalBoxIntersection (T.packet.box k) (F.boxAt x owner)).finsetCells := by
  have hd : (↑(Finset.univ : Finset (Fin T.packet.count)) : Set (Fin T.packet.count)).PairwiseDisjoint
      (fun k => (T.packet.box k).finsetCells) := by
    intro k _ l _ hne
    apply Finset.disjoint_left.mpr
    intro z hz hz'
    exact Set.disjoint_left.mp (T.packet.internal_disjoint hne)
      (((T.packet.box k).mem_finsetCells_iff z).mp hz) (((T.packet.box l).mem_finsetCells_iff z).mp hz')
  have hv := actualCarrierVector_biUnion F x P Finset.univ (fun k => (T.packet.box k).finsetCells) hd (F.boxAt x owner)
  change actualCarrierVector F x P T.region (F.boxAt x owner) = _ at hv
  rw [hv]
  apply Finset.sum_congr rfl
  intro k _
  unfold actualCarrierVector
  rw [actualCarrierFragment_eq_inter F x _ ⟨owner, rfl⟩]
  have hc : (literalBoxIntersection (T.packet.box k) (F.boxAt x owner)).finsetCells =
      (T.packet.box k).finsetCells ∩ runGeometryCells (F.boxAt x owner) := by
    simpa only [runGeometryCells_eq_finsetCells_palette] using
      runGeometryCells_literalBoxIntersection (T.packet.box k) (F.boxAt x owner)
  rw [hc]

theorem packet_owner_fragment_charge_sum (owner : Site 4) :
    (∑ r ∈ activePacketOwnerFragments packet owner, finiteRegionCharge P (packetOwnerFragment packet owner r).finsetCells) =
      ∑ a : α, actualCarrierVector F x P (packet a).region (F.boxAt x owner) := by
  trans ∑ r : PacketCarrierIndex packet, finiteRegionCharge P (packetOwnerFragment packet owner r).finsetCells
  · apply Finset.sum_subset (Finset.filter_subset _ _)
    intro r _ hr
    have hn : ¬ (packetOwnerFragment packet owner r).finsetCells.Nonempty := by
      intro h
      exact hr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
    rw [Finset.not_nonempty_iff_eq_empty.mp hn]
    simp [finiteRegionCharge]
  · change (∑ r : (Σ a : α, Fin (packet a).packet.count),
        finiteRegionCharge P (packetOwnerFragment packet owner r).finsetCells) = _
    rw [Fintype.sum_sigma]
    apply Finset.sum_congr rfl
    intro a _
    exact ((packet a).owner_vector_eq_carrier_fragments owner).symm

theorem activePacketOwnerFragments_card_le (owner : Site 4) :
    (activePacketOwnerFragments packet owner).card ≤ ∑ a : α, (packet a).packet.count := by
  have hc := Finset.card_le_card (Finset.filter_subset
    (fun r : PacketCarrierIndex packet => (packetOwnerFragment packet owner r).finsetCells.Nonempty) Finset.univ)
  simpa only [Finset.card_univ, Fintype.card_sigma, Fintype.card_fin] using hc

theorem packet_owner_fragment_union (owner : Site 4) :
    (activePacketOwnerFragments packet owner).biUnion (fun r => (packetOwnerFragment packet owner r).finsetCells) =
      (F.boxAt x owner).finsetCells ∩ Finset.univ.biUnion (fun a : α => (packet a).region) := by
  ext z
  constructor
  · intro hz
    obtain ⟨r, _, hz⟩ := Finset.mem_biUnion.mp hz
    have hz' := (mem_literalBoxIntersection _ _ z).mp (((packetOwnerFragment packet owner r).mem_finsetCells_iff z).mp hz)
    exact Finset.mem_inter.mpr ⟨((F.boxAt x owner).mem_finsetCells_iff z).mpr hz'.2,
      Finset.mem_biUnion.mpr ⟨r.1, Finset.mem_univ _, Finset.mem_biUnion.mpr
        ⟨r.2, Finset.mem_univ _, (((packet r.1).packet.box r.2).mem_finsetCells_iff z).mpr hz'.1⟩⟩⟩
  · intro hz
    obtain ⟨hzH, hzU⟩ := Finset.mem_inter.mp hz
    obtain ⟨a, _, hzU⟩ := Finset.mem_biUnion.mp hzU
    obtain ⟨k, _, hzB⟩ := Finset.mem_biUnion.mp hzU
    have hfrag : z ∈ (packetOwnerFragment packet owner ⟨a, k⟩).finsetCells := by
      apply (HalfOpenLatticeBox.mem_finsetCells_iff _ _).mpr
      exact (mem_literalBoxIntersection _ _ z).mpr
        ⟨(((packet a).packet.box k).mem_finsetCells_iff z).mp hzB, ((F.boxAt x owner).mem_finsetCells_iff z).mp hzH⟩
    exact Finset.mem_biUnion.mpr ⟨⟨a, k⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨z, hfrag⟩⟩, hfrag⟩

theorem exists_directionalResidualCertificate_of_actual_packets
    (M : ℕ) (movie : Fin 4) (g0 K B0 G : ℕ) (owner : Site 4)
    (holeKind : PacketCarrierIndex packet → DirectionalHoleKind movie)
    (hcount : (∑ a : α, (packet a).packet.count) ≤ K)
    (hadmissible : ∀ r ∈ activePacketOwnerFragments packet owner,
      DirectionalHoleAdmissible (F.boxAt x owner) (packetOwnerFragment packet owner r) movie M g0 B0 G (holeKind r))
    (hsep : (activePacketOwnerFragments packet owner : Set (PacketCarrierIndex packet)).Pairwise fun r s =>
      (packetOwnerFragment packet owner r).SeparatedBy (packetOwnerFragment packet owner s) (G : ℤ))
    (hvector : (∑ a : α, actualCarrierVector F x P (packet a).region (F.boxAt x owner)) =
      finiteRegionCharge P (F.boxAt x owner).finsetCells) :
    Nonempty (DirectionalResidualCertificate P M movie g0 K B0 G (F.boxAt x owner)
      ((F.boxAt x owner).finsetCells \ Finset.univ.biUnion (fun a : α => (packet a).region))) := by
  have hc := (activePacketOwnerFragments_card_le packet owner).trans hcount
  have hb := (packet_owner_fragment_charge_sum packet owner).trans hvector
  have certificate := exists_directionalResidualCertificate_of_balanced_holes P M movie g0 K B0 G
    (F.boxAt x owner) (activePacketOwnerFragments packet owner) (packetOwnerFragment packet owner) holeKind hc hadmissible hsep hb
  have hres : (F.boxAt x owner).finsetCells \
      (activePacketOwnerFragments packet owner).biUnion (fun r => (packetOwnerFragment packet owner r).finsetCells) =
      (F.boxAt x owner).finsetCells \ Finset.univ.biUnion (fun a : α => (packet a).region) := by
    rw [packet_owner_fragment_union]
    ext z
    simp only [Finset.mem_sdiff, Finset.mem_inter]
    tauto
  rwa [hres] at certificate

end

end ContinuousRectangleTilings
