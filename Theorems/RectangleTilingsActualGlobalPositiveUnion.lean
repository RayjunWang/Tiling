import Theorems.RectangleTilingsActualGlobalPaletteSeparation

/-!
# Actual global positive palette unions

Physical packet data carry literal endpoint witnesses and an actual support
bound. Regulated level separation and local private indices then derive
global disjointness and the exact entire owner vector of every finite union.
-/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

open scoped BigOperators Classical

structure ActualProtectedPositivePacket {nearFactor gap : ℕ}
    (F : RegulatedFaceFamily 4 nearFactor gap) (x : FreeBinaryShift 4) (P : Finset (Box 4))
    (A R extent pitch clearance : ℕ) (anchor : Site 4) (slot : ℕ) (kind : CoreRodPaletteKind) where
  center : Site 4
  packet : ProtectedPositivePacket P center (extent : ℤ) (pitch : ℤ) (clearance : ℤ) slot kind
  levels : ∀ i, center i ∈ actualEndpointLevels F x A anchor i
  near : ∀ k z, z ∈ (packet.box k).cells → CoordinateDistLE (R * F.scale) z anchor

def ActualProtectedPositivePacket.region {nearFactor gap : ℕ}
    {F : RegulatedFaceFamily 4 nearFactor gap} {x : FreeBinaryShift 4} {P : Finset (Box 4)}
    {A R extent pitch clearance : ℕ} {anchor : Site 4} {slot : ℕ} {kind : CoreRodPaletteKind}
    (T : ActualProtectedPositivePacket F x P A R extent pitch clearance anchor slot kind) : Finset (Site 4) :=
  T.packet.region

theorem ActualProtectedPositivePacket.disjoint_region {nearFactor gap A R extent slots pitch clearance s t : ℕ}
    {F : RegulatedFaceFamily 4 nearFactor gap} {x : FreeBinaryShift 4} {P : Finset (Box 4)}
    {p q : Site 4} {kind₁ kind₂ : CoreRodPaletteKind}
    (S : ActualProtectedPositivePacket F x P A R extent pitch clearance p s kind₁)
    (T : ActualProtectedPositivePacket F x P A R extent pitch clearance q t kind₂)
    (hvalid : kind₂.IsProper) (hs : s < slots) (ht : t < slots)
    (hindices : CoordinateDistLE ((2 * R) * F.scale) q p → s ≠ t)
    (hfactor : 2 * A + 2 * R ≤ nearFactor) (hclear : extent ≤ clearance)
    (hbudget : extent + 2 * paletteTubeRadius slots pitch clearance ≤ gap) :
    Disjoint S.region T.region := by
  apply Finset.disjoint_left.mpr
  intro z hzS hzT
  obtain ⟨k, _, hk⟩ := Finset.mem_biUnion.mp hzS
  obtain ⟨l, _, hl⟩ := Finset.mem_biUnion.mp hzT
  exact Set.disjoint_left.mp (actual_coreRodPalette_disjoint F x (S.packet.palette k) (T.packet.palette l)
    hvalid hs ht S.levels T.levels (S.near k) (T.near l) hindices hfactor hclear hbudget)
    (((S.packet.box k).mem_finsetCells_iff z).mp hk) (((T.packet.box l).mem_finsetCells_iff z).mp hl)

theorem actual_global_positive_palette_union {ι : Type*} [DecidableEq ι]
    {nearFactor gap A R extent slots pitch clearance : ℕ}
    (F : RegulatedFaceFamily 4 nearFactor gap) (x : FreeBinaryShift 4) (P : Finset (Box 4))
    (indices : Finset ι) (anchor : ι → Site 4) (slot : ι → ℕ) (kind : ι → CoreRodPaletteKind)
    (packet : ∀ r, ActualProtectedPositivePacket F x P A R extent pitch clearance (anchor r) (slot r) (kind r))
    (hvalid : ∀ r ∈ indices, (kind r).IsProper) (hslots : ∀ r ∈ indices, slot r < slots)
    (hindices : ∀ r ∈ indices, ∀ s ∈ indices, r ≠ s →
      CoordinateDistLE ((2 * R) * F.scale) (anchor s) (anchor r) → slot r ≠ slot s)
    (hfactor : 2 * A + 2 * R ≤ nearFactor) (hclear : extent ≤ clearance)
    (hbudget : extent + 2 * paletteTubeRadius slots pitch clearance ≤ gap) :
    FiniteRegionTiling P (indices.biUnion (fun r => (packet r).region)) ∧ ∀ H,
      actualCarrierVector F x P (indices.biUnion (fun r => (packet r).region)) H =
        ∑ r ∈ indices, actualCarrierVector F x P (packet r).region H := by
  have hd : (indices : Set ι).PairwiseDisjoint (fun r => (packet r).region) := by
    intro r hr s hs hne
    exact (packet r).disjoint_region (packet s) (hvalid s hs) (hslots r hr) (hslots s hs)
      (hindices r hr s hs hne) hfactor hclear hbudget
  exact ⟨FiniteRegionTiling.biUnion indices _ hd (fun r _ => (packet r).packet.tiling),
    fun H => actualCarrierVector_biUnion F x P indices _ hd H⟩

theorem actualEndpointLevels_recenter {d nearFactor gap A H : ℕ}
    (F : RegulatedFaceFamily d nearFactor gap) (x : FreeBinaryShift d) (p q : Site d)
    (hpq : CoordinateDistLE (H * F.scale) p q) (i : Fin d) :
    actualEndpointLevels F x A p i ⊆ actualEndpointLevels F x (A + H) q i := by
  intro a ha
  obtain ⟨B, hB, he⟩ := (mem_actualEndpointLevels F x A p i a).mp ha
  obtain ⟨w, hw, hwp⟩ := nearbyAssignedBoxes_site_witness F x A p hB
  have hwq : CoordinateDistLE ((A + H) * F.scale) w q :=
    (hwp.triangle hpq).mono (by nlinarith)
  exact (mem_actualEndpointLevels F x (A + H) q i a).mpr
    ⟨B, hw ▸ nearbyAssignedBoxes_mem F x (A + H) q w hwq, he⟩

def ActualProtectedPositivePacket.reanchor {nearFactor gap A R H extent pitch clearance slot : ℕ}
    {F : RegulatedFaceFamily 4 nearFactor gap} {x : FreeBinaryShift 4} {P : Finset (Box 4)}
    {p : Site 4} {kind : CoreRodPaletteKind}
    (T : ActualProtectedPositivePacket F x P A R extent pitch clearance p slot kind)
    (q : Site 4) (hpq : CoordinateDistLE (H * F.scale) p q) :
    ActualProtectedPositivePacket F x P (A + H) (R + H) extent pitch clearance q slot kind where
  center := T.center
  packet := T.packet
  levels i := actualEndpointLevels_recenter F x p q hpq i (T.levels i)
  near k z hz := ((T.near k z hz).triangle hpq).mono (by nlinarith)

theorem ActualProtectedPositivePacket.reanchor_region {nearFactor gap A R H extent pitch clearance slot : ℕ}
    {F : RegulatedFaceFamily 4 nearFactor gap} {x : FreeBinaryShift 4} {P : Finset (Box 4)}
    {p : Site 4} {kind : CoreRodPaletteKind}
    (T : ActualProtectedPositivePacket F x P A R extent pitch clearance p slot kind)
    (q : Site 4) (hpq : CoordinateDistLE (H * F.scale) p q) :
    (T.reanchor q hpq).region = T.region := rfl

def ProtectedCoreRelocation.toActualProtectedPositivePacket
    {nearFactor gap M extent pitch clearance padding slot : ℕ}
    {F : RegulatedFaceFamily 4 nearFactor gap} {x : FreeBinaryShift 4} {P : Finset (Box 4)}
    {B : HalfOpenLatticeBox 4} {cuts : Finset (Fin 4)}
    (S : ActualAtomicStratum F x B cuts) (junction : Site 4)
    (T : ProtectedCoreRelocation M B S.box (actualCorePaletteBase S junction)
      (extent : ℤ) (pitch : ℤ) (clearance : ℤ) (padding : ℤ) cuts slot)
    (hplane : ∀ i, junction i ∈ actualEndpointLevels F x 3 B.lower i)
    (hTile : FiniteRegionTiling P (runGeometryCells B)) :
    ActualProtectedPositivePacket F x P 3 3 extent pitch clearance B.lower slot (.core cuts) where
  center := actualCorePaletteBase S junction
  packet := T.toProtectedPositivePacket hTile
  levels i := by
    by_cases hi : i ∈ cuts
    · simpa only [actualCorePaletteBase, if_pos hi] using hplane i
    · simpa only [actualCorePaletteBase, if_neg hi] using (S.free_atom i hi).lower_mem
  near _ z hz := by
    apply S.near z
    intro i
    have hn := T.nested i
    exact ⟨hn.1.trans (hz i).1, (hz i).2.trans_le hn.2.2⟩

end ContinuousRectangleTilings
