import Theorems.RectangleTilingsActualCompactReplacementFamilies

/-!
# Private palette placement of actual compact replacement components

The actual atomic-stratum width gives room for every bounded private
index. Zero boundary contact is retained throughout all literal correction
runs. The original owner vector is kept as a literal correction identity.
-/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

open scoped BigOperators Classical

theorem exists_actual_core_placement_of_padded_stratum
    {nearFactor gap padding extent slots pitch clearance M : ℕ}
    (F : RegulatedFaceFamily 4 nearFactor gap) (x : FreeBinaryShift 4)
    (B : HalfOpenLatticeBox 4) (S : ActualAtomicStratum F x B (actualCoreCuts F x B))
    (hnear : 6 ≤ nearFactor) (hM : 0 < M)
    (hbound : ∀ i, B.upper i - B.lower i ≤ (extent : ℤ))
    (hpad : BoxEndpointsPadded B S.box (padding : ℤ))
    (hbudget : 2 * clearance + slots * pitch ≤ gap) (hclear : padding ≤ clearance)
    (hroom : (extent : ℤ) + (M : ℤ) + (padding : ℤ) ≤ pitch) (slot : Fin slots) :
    ∃ junction : Site 4,
      (∀ i ∈ actualCoreCuts F x B, junction i ∈ actualEndpointLevels F x 3 B.lower i) ∧
      Nonempty (ProtectedCoreRelocation M B S.box (actualCorePaletteBase S junction)
        extent pitch clearance padding (actualCoreCuts F x B) slot.val) := by
  have hex (i : Fin 4) : ∃ level : ℤ, i ∈ actualCoreCuts F x B →
      level ∈ actualEndpointLevels F x 3 B.lower i ∧ B.lower i < level ∧ level < B.upper i := by
    by_cases hi : i ∈ actualCoreCuts F x B
    · obtain ⟨level, hl, hcross⟩ := (Finset.mem_filter.mp hi).2
      exact ⟨level, fun _ => ⟨hl, hcross⟩⟩
    · exact ⟨0, fun h => False.elim (hi h)⟩
  choose junction hjunction using hex
  refine ⟨junction, fun i hi => (hjunction i hi).1, ?_⟩
  apply exists_protectedCoreRelocation M hM B S.box (actualCorePaletteBase S junction)
    (actualCoreCuts F x B) extent pitch clearance padding slot.val (fun _ => true)
    S.nested hpad (Nat.cast_nonneg _)
  · intro i hi
    have hc := (hjunction i hi).2
    have hb := hbound i
    simp only [actualCorePaletteBase, if_pos hi]
    exact ⟨by omega, by omega⟩
  · intro i _
    have hb := hbound i
    omega
  · intro i hi
    have h := (S.private_slot_capacity hnear slots pitch clearance hbudget slot i hi).1
    have hc : (padding : ℤ) ≤ clearance := by exact_mod_cast hclear
    simp only [protectedLaneLower, if_true, actualCorePaletteBase, if_neg hi]
    omega
  · intro i hi
    have h := (S.private_slot_capacity hnear slots pitch clearance hbudget slot i hi).2
    have hc : (0 : ℤ) ≤ clearance := Nat.cast_nonneg _
    simp only [protectedLaneLower, if_true, actualCorePaletteBase, if_neg hi]
    simp only [add_mul, one_mul] at h
    omega

theorem ProtectedCoreRelocation.actual_packet_region
    {nearFactor gap M extent pitch clearance padding slot : ℕ}
    {F : RegulatedFaceFamily 4 nearFactor gap} {x : FreeBinaryShift 4} {P : Finset (Box 4)}
    {B : HalfOpenLatticeBox 4} {cuts : Finset (Fin 4)}
    (S : ActualAtomicStratum F x B cuts) (junction : Site 4)
    (T : ProtectedCoreRelocation M B S.box (actualCorePaletteBase S junction)
      extent pitch clearance padding cuts slot)
    (hplane : ∀ i ∈ cuts, junction i ∈ actualEndpointLevels F x 3 B.lower i)
    (hTile : FiniteRegionTiling P (runGeometryCells B)) :
    (T.toActualProtectedPositivePacket_of_cut_levels S junction hplane hTile).region =
      runGeometryCells (B.translate T.shift) := by
  simp [ProtectedCoreRelocation.toActualProtectedPositivePacket_of_cut_levels,
    ActualProtectedPositivePacket.region, ProtectedCoreRelocation.toProtectedPositivePacket,
    ProtectedPositivePacket.region, runGeometryCells_eq_finsetCells_palette]

theorem exists_actual_private_positive_core_packet
    {nearFactor gap padding extent slots pitch clearance M : ℕ} {P : Finset (Box 4)}
    (F : RegulatedFaceFamily 4 nearFactor gap) (x : FreeBinaryShift 4)
    (B : HalfOpenLatticeBox 4) (S : ActualAtomicStratum F x B (actualCoreCuts F x B))
    (hnear : 6 ≤ nearFactor) (hM : 0 < M)
    (hbound : ∀ i, B.upper i - B.lower i ≤ (extent : ℤ))
    (hpad : BoxEndpointsPadded B S.box (padding : ℤ))
    (hTile : FiniteRegionTiling P (runGeometryCells B))
    (hbudget : 2 * clearance + slots * pitch ≤ gap) (hclear : padding ≤ clearance)
    (hroom : (extent : ℤ) + (M : ℤ) + (padding : ℤ) ≤ pitch) (slot : Fin slots) :
    ∃ junction : Site 4,
      ∃ T : ProtectedCoreRelocation M B S.box (actualCorePaletteBase S junction)
        extent pitch clearance padding (actualCoreCuts F x B) slot.val,
      ∃ packet : ActualProtectedPositivePacket F x P 3 3 extent pitch clearance B.lower
        slot.val (.core (actualCoreCuts F x B)),
        packet.region = runGeometryCells (B.translate T.shift) ∧
        (∀ H, actualCarrierVector F x P packet.region H +
          (∑ i : Fin 4, (T.move i).correction F x P H) =
            actualCarrierVector F x P (runGeometryCells B) H) := by
  obtain ⟨junction, hlevel, ⟨T⟩⟩ := exists_actual_core_placement_of_padded_stratum F x B S
    hnear hM hbound hpad hbudget hclear hroom slot
  let packet := T.toActualProtectedPositivePacket_of_cut_levels S junction hlevel hTile
  have hreg : packet.region = runGeometryCells (B.translate T.shift) :=
    T.actual_packet_region S junction hlevel hTile
  refine ⟨junction, T, packet, hreg, ?_⟩
  intro H
  rw [hreg]
  exact T.exact_owner_vector F x P S.nested H

end ContinuousRectangleTilings
