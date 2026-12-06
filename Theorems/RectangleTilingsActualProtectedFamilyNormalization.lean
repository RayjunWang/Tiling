import Theorems.RectangleTilingsProtectedFamilyDirectionalSelection

/-!
# Normalize genuinely constructed actual positive packet families

The complete physical family is normalized at once. Its actual endpoint
witnesses, full charge vector, carrier count and literal directional
owner fragments become certificates for finite-chart selection.
-/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

open scoped BigOperators Classical

section

variable {nearFactor gap A R extent pitch clearance margin : ℕ}
    {F : RegulatedFaceFamily 4 nearFactor gap} {x : FreeBinaryShift 4} {P : Finset (Box 4)}
    {p : Site 4} {ι : Type*} [Fintype ι] {slot : ι → ℕ} {kind : ι → CoreRodPaletteKind}
    (packet : ∀ r, ActualProtectedPositivePacket F x P A R extent pitch clearance p (slot r) (kind r))
    (movie : Fin 4) (holeKind : ∀ r, Fin (packet r).packet.count → DirectionalHoleKind movie)
    (hinternal : ∀ r, Pairwise fun k l => ((packet r).packet.box k).SeparatedBy ((packet r).packet.box l) (margin : ℤ))

def normalizedActualPacket (r : ι) :
    RelativeProtectedPacket P movie (R * F.scale) extent pitch clearance :=
  (packet r).normalizeProtected movie (holeKind r) margin (hinternal r)

omit [Fintype ι] in
theorem normalizedActualPacket_region (r : ι) :
    (normalizedActualPacket packet movie holeKind hinternal r).positiveRegion.region =
      (packet r).region.image (fun z => -p + z) := by
  change ((packet r).packet.translate (-p)).region = _
  exact (packet r).packet.translate_region (-p)

def normalizeActualProtectedFamily
    (hdisjoint : Pairwise fun r s => Disjoint (packet r).region (packet s).region) :
    RelativeProtectedPacketFamily P movie (R * F.scale) extent pitch clearance where
  packets := Finset.univ.image (normalizedActualPacket packet movie holeKind hinternal)
  disjoint := by
    intro U hU V hV hne
    obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hU
    obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp hV
    have hrs : r ≠ s := fun he => hne (congrArg (normalizedActualPacket packet movie holeKind hinternal) he)
    change Disjoint (normalizedActualPacket packet movie holeKind hinternal r).positiveRegion.region
      (normalizedActualPacket packet movie holeKind hinternal s).positiveRegion.region
    rw [normalizedActualPacket_region, normalizedActualPacket_region]
    apply Finset.disjoint_left.mpr
    intro z hz hz'
    obtain ⟨u, hu, heu⟩ := Finset.mem_image.mp hz
    obtain ⟨v, hv, hev⟩ := Finset.mem_image.mp hz'
    have huv : u = v := add_left_cancel (heu.trans hev.symm)
    exact Finset.disjoint_left.mp (hdisjoint hrs) hu (huv.symm ▸ hv)

variable (hdisjoint : Pairwise fun r s => Disjoint (packet r).region (packet s).region)

theorem normalizeActualProtectedFamily_atAnchor :
    (normalizeActualProtectedFamily packet movie holeKind hinternal hdisjoint).positiveRegion.atAnchor p =
      Finset.univ.biUnion (fun r : ι => (packet r).region) := by
  rw [RelativeProtectedPacketFamily.atAnchor_region]
  ext z
  simp only [normalizeActualProtectedFamily, Finset.mem_biUnion, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨U, ⟨r, rfl⟩, hz⟩
    exact ⟨r, by simpa only [normalizedActualPacket, ActualProtectedPositivePacket.normalizeProtected_region] using hz⟩
  · rintro ⟨r, hz⟩
    refine ⟨normalizedActualPacket packet movie holeKind hinternal r, ⟨r, rfl⟩, ?_⟩
    simpa only [normalizedActualPacket, ActualProtectedPositivePacket.normalizeProtected_region] using hz

theorem normalizeActualProtectedFamily_centers :
    ∀ center ∈ (normalizeActualProtectedFamily packet movie holeKind hinternal hdisjoint).centers, ∀ i,
      p i + center i ∈ actualEndpointLevels F x A p i := by
  intro center hc i
  obtain ⟨U, hU, rfl⟩ := Finset.mem_image.mp hc
  obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hU
  change p i + (-p + (packet r).center) i ∈ actualEndpointLevels F x A p i
  simpa only [Pi.add_apply, Pi.neg_apply, add_neg_cancel_left] using (packet r).levels i

theorem normalizeActualProtectedFamily_count (hslot : Function.Injective slot) :
    (normalizeActualProtectedFamily packet movie holeKind hinternal hdisjoint).carrierCount =
      ∑ r : ι, (packet r).packet.count := by
  have hi : Function.Injective (normalizedActualPacket packet movie holeKind hinternal) := by
    intro r s he
    exact hslot (congrArg RelativeProtectedPacket.slot he)
  unfold RelativeProtectedPacketFamily.carrierCount normalizeActualProtectedFamily
  rw [Finset.sum_image (fun r _ s _ he => hi he)]
  rfl

theorem normalizeActualProtectedFamily_vector (H : HalfOpenLatticeBox 4) :
    actualCarrierVector F x P
      ((normalizeActualProtectedFamily packet movie holeKind hinternal hdisjoint).positiveRegion.atAnchor p) H =
        ∑ r : ι, actualCarrierVector F x P (packet r).region H := by
  rw [normalizeActualProtectedFamily_atAnchor]
  exact actualCarrierVector_biUnion F x P Finset.univ _ (fun _ _ _ _ hne => hdisjoint hne) H

theorem normalizeActualProtectedFamily_directional {M g0 B0 G : ℕ}
    (hadmissible : ∀ r k owner,
      (∃ z, z ∈ ((packet r).packet.box k).cells ∧ z ∈ (F.boxAt x owner).cells) →
      DirectionalHoleAdmissible (F.boxAt x owner)
        (literalBoxIntersection ((packet r).packet.box k) (F.boxAt x owner)) movie M g0 B0 G (holeKind r k)) :
    (normalizeActualProtectedFamily packet movie holeKind hinternal hdisjoint).PhysicalDirectional F x p M g0 B0 G := by
  intro U hU k owner hne
  obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hU
  have hbox : ((normalizedActualPacket packet movie holeKind hinternal r).geometry.box k).translate p =
      (packet r).packet.box k := by
    change (((packet r).packet.box k).translate (-p)).translate p = _
    rw [HalfOpenLatticeBox.translate_add, add_neg_cancel, HalfOpenLatticeBox.translate_zero]
  change DirectionalHoleAdmissible (F.boxAt x owner)
    (literalBoxIntersection (((normalizedActualPacket packet movie holeKind hinternal r).geometry.box k).translate p)
      (F.boxAt x owner)) movie M g0 B0 G (holeKind r k)
  rw [hbox] at hne ⊢
  exact hadmissible r k owner hne

end

end ContinuousRectangleTilings
