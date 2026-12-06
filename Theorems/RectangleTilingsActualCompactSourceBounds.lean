import Theorems.RectangleTilingsActualRunPaletteCapacity

/-!
# Canonical source bounds for compact components and their correction packets

The finite compact work-box bound is selected before the regulated scale.
Its components stay within two scales of the original core corner and five
scales of the genuine owner anchor used by the incoming request code.
-/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

open scoped Classical

theorem compactPacketComponent_lower_near_core {nearFactor gap : ℕ}
    (F : RegulatedFaceFamily 4 nearFactor gap) (C B : HalfOpenLatticeBox 4)
    (width : ℕ) (collar : ℤ) (_hc : 0 ≤ collar)
    (hwidth : ∀ i, C.upper i - C.lower i ≤ (width : ℤ))
    (hbudget : (width : ℤ) + collar ≤ (gap : ℤ))
    (hn : B.IsNestedIn (compactPacketWorkBox C collar)) :
    CoordinateDistLE (2 * F.scale) B.lower C.lower := by
  have hg : gap ≤ 2 * F.scale := by have h := F.gap_lt_width; omega
  have hg' : (gap : ℤ) ≤ 2 * (F.scale : ℤ) := by exact_mod_cast hg
  intro i
  have hlo := (hn i).1
  have hhi := (hn i).2
  have hw := hwidth i
  have hw0 : (0 : ℤ) ≤ width := Nat.cast_nonneg _
  change C.lower i - collar ≤ B.lower i at hlo
  change B.lower i ≤ B.upper i ∧ B.upper i ≤ C.upper i + collar at hhi
  rw [abs_le]
  change -(2 * (F.scale : ℤ)) ≤ B.lower i - C.lower i ∧ B.lower i - C.lower i ≤ 2 * (F.scale : ℤ)
  constructor <;> omega

theorem actual_owner_lower_near_reference {d nearFactor gap : ℕ}
    (F : RegulatedFaceFamily d nearFactor gap) (x : FreeBinaryShift d) (reference : Site d) :
    CoordinateDistLE (3 * F.scale) reference (F.boxAt x reference).lower := by
  have hp : (F.boxAt x reference).lower ∈ (F.boxAt x reference).cells := by
    intro i
    have h := (F.boxAt_width x reference i).1
    have hg : (0 : ℤ) ≤ gap := Nat.cast_nonneg _
    exact ⟨le_rfl, by omega⟩
  exact (actual_coarse_site_near_reference F x reference hp).symm

theorem compactPacketComponent_lower_near_request_anchor {nearFactor gap : ℕ}
    (F : RegulatedFaceFamily 4 nearFactor gap) (x : FreeBinaryShift 4)
    (C B : HalfOpenLatticeBox 4) (width : ℕ) (collar : ℤ) (hc : 0 ≤ collar)
    (hwidth : ∀ i, C.upper i - C.lower i ≤ (width : ℤ))
    (hbudget : (width : ℤ) + collar ≤ (gap : ℤ))
    (hn : B.IsNestedIn (compactPacketWorkBox C collar)) :
    CoordinateDistLE (5 * F.scale) B.lower (F.boxAt x C.lower).lower :=
  ((compactPacketComponent_lower_near_core F C B width collar hc hwidth hbudget hn).triangle
    (actual_owner_lower_near_reference F x C.lower)).mono (by omega)

def ActualProtectedPositivePacket.reanchor_compactComponent
    {nearFactor gap A R extent pitch clearance slot : ℕ}
    {F : RegulatedFaceFamily 4 nearFactor gap} {x : FreeBinaryShift 4} {P : Finset (Box 4)}
    {C B : HalfOpenLatticeBox 4} {kind : CoreRodPaletteKind}
    (T : ActualProtectedPositivePacket F x P A R extent pitch clearance B.lower slot kind)
    (width : ℕ) (collar : ℤ) (hc : 0 ≤ collar)
    (hwidth : ∀ i, C.upper i - C.lower i ≤ (width : ℤ))
    (hbudget : (width : ℤ) + collar ≤ (gap : ℤ))
    (hn : B.IsNestedIn (compactPacketWorkBox C collar)) :
    ActualProtectedPositivePacket F x P (A + 5) (R + 5) extent pitch clearance
      (F.boxAt x C.lower).lower slot kind :=
  T.reanchor _ (compactPacketComponent_lower_near_request_anchor F x C B width collar hc hwidth hbudget hn)

theorem ActualProtectedPositivePacket.reanchor_compactComponent_region
    {nearFactor gap A R extent pitch clearance slot : ℕ}
    {F : RegulatedFaceFamily 4 nearFactor gap} {x : FreeBinaryShift 4} {P : Finset (Box 4)}
    {C B : HalfOpenLatticeBox 4} {kind : CoreRodPaletteKind}
    (T : ActualProtectedPositivePacket F x P A R extent pitch clearance B.lower slot kind)
    (width : ℕ) (collar : ℤ) (hc : 0 ≤ collar)
    (hwidth : ∀ i, C.upper i - C.lower i ≤ (width : ℤ))
    (hbudget : (width : ℤ) + collar ≤ (gap : ℤ))
    (hn : B.IsNestedIn (compactPacketWorkBox C collar)) :
    (T.reanchor_compactComponent width collar hc hwidth hbudget hn).region = T.region := rfl

theorem actualEndpointLevels_mono_radius {d nearFactor gap A B : ℕ}
    (F : RegulatedFaceFamily d nearFactor gap) (x : FreeBinaryShift d) (anchor : Site d)
    (hAB : A ≤ B) (i : Fin d) : actualEndpointLevels F x A anchor i ⊆ actualEndpointLevels F x B anchor i := by
  intro a ha
  obtain ⟨C, hC, he⟩ := (mem_actualEndpointLevels F x A anchor i a).mp ha
  obtain ⟨u, hu, hnear⟩ := nearbyAssignedBoxes_site_witness F x A anchor hC
  exact (mem_actualEndpointLevels F x B anchor i a).mpr
    ⟨C, hu ▸ nearbyAssignedBoxes_mem F x B anchor u (hnear.mono (Nat.mul_le_mul_right _ hAB)), he⟩

def ActualProtectedPositivePacket.enlarge_neighborhood
    {nearFactor gap A A' R R' extent pitch clearance slot : ℕ}
    {F : RegulatedFaceFamily 4 nearFactor gap} {x : FreeBinaryShift 4} {P : Finset (Box 4)}
    {anchor : Site 4} {kind : CoreRodPaletteKind}
    (T : ActualProtectedPositivePacket F x P A R extent pitch clearance anchor slot kind)
    (hA : A ≤ A') (hR : R ≤ R') :
    ActualProtectedPositivePacket F x P A' R' extent pitch clearance anchor slot kind where
  center := T.center
  packet := T.packet
  levels i := actualEndpointLevels_mono_radius F x anchor hA i (T.levels i)
  near k z hz := (T.near k z hz).mono (Nat.mul_le_mul_right _ hR)

def ActualProtectedPositivePacket.enlarge_extent
    {nearFactor gap A R extent extent' pitch clearance slot : ℕ}
    {F : RegulatedFaceFamily 4 nearFactor gap} {x : FreeBinaryShift 4} {P : Finset (Box 4)}
    {anchor : Site 4} {kind : CoreRodPaletteKind}
    (T : ActualProtectedPositivePacket F x P A R extent pitch clearance anchor slot kind)
    (he : extent ≤ extent') :
    ActualProtectedPositivePacket F x P A R extent' pitch clearance anchor slot kind where
  center := T.center
  packet := T.packet.enlarge_extent (by exact_mod_cast he)
  levels := T.levels
  near := T.near

theorem actual_packet_anchor_near_owner {nearFactor gap A R extent pitch clearance slot : ℕ}
    {F : RegulatedFaceFamily 4 nearFactor gap} {x : FreeBinaryShift 4} {P : Finset (Box 4)}
    {anchor reference : Site 4} {kind : CoreRodPaletteKind}
    (T : ActualProtectedPositivePacket F x P A R extent pitch clearance anchor slot kind)
    {z : Site 4} (hz : z ∈ T.region) (hzOwner : z ∈ (F.boxAt x reference).cells) :
    CoordinateDistLE ((R + 3) * F.scale) anchor reference := by
  obtain ⟨k, _, hk⟩ := Finset.mem_biUnion.mp hz
  have hNear := T.near k z (((T.packet.box k).mem_finsetCells_iff z).mp hk)
  exact (hNear.symm.triangle (actual_coarse_site_near_reference F x reference hzOwner)).mono (by nlinarith)

end ContinuousRectangleTilings
