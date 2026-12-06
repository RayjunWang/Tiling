import Theorems.RectangleTilingsActualFamilyEndpointPadding

/-!
# Endpoint padding for actual selected compact cores

The owner-domain and witness-chart hypotheses are derived from the real
joint fibre. A marking reach of seven coarse scales sees every endpoint
needed by the atomic-stratum construction. No four-plane junction is an
assumption of the padding theorem.
-/

set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section

namespace ContinuousRectangleTilings

open scoped Classical

theorem actual_local_family_owner_anchors {nearFactor gap reach margin : ℕ}
    (F : RegulatedFaceFamily 4 nearFactor gap) (x : FreeBinaryShift 4)
    (R : Box 4) (phase : Offset R)
    (hexcl : MarkedPlaneExclusion (MacroGridFaceMarked (F.boxAt x) R phase reach margin))
    (owner : Site 4) (q : LocalClassIndex F x R phase reach margin owner)
    (t : Offset (localCatalogueFamily F x R phase reach margin hexcl owner q).family.count) :
    periodicGridAnchor R phase ((localCatalogueFamily F x R phase reach margin hexcl owner q).lower + offsetVector t) ∈
      (F.boxAt x owner).cells := by
  have ht := (localCatalogueFamily F x R phase reach margin hexcl owner q).index_mem t
  have hI := (Finset.mem_filter.mp ht).1
  exact (mem_actualOwnerIndexDomain F x R phase owner _).mp hI

theorem actual_local_family_chart_contains_nearby {nearFactor gap reach margin : ℕ}
    (F : RegulatedFaceFamily 4 nearFactor gap) (x : FreeBinaryShift 4)
    (R : Box 4) (phase : Offset R)
    (hexcl : MarkedPlaneExclusion (MacroGridFaceMarked (F.boxAt x) R phase reach margin))
    (owner : Site 4) (q : LocalClassIndex F x R phase reach margin owner)
    (hreach : 3 * F.scale ≤ reach) :
    nearbyAssignedBoxes F x 3 (localCatalogueFamily F x R phase reach margin hexcl owner q).family.origin ⊆
      localWitnessBoxes F x R phase reach owner := by
  let T := localCatalogueFamily F x R phase reach margin hexcl owner q
  have hzero := T.index_mem T.family.zeroIndex
  have hzeroI := (Finset.mem_filter.mp hzero).1
  have hoff : offsetVector T.family.zeroIndex = 0 := by
    funext i
    simp [offsetVector, AlignedAnchorClass.zeroIndex]
  have hlowerI : T.lower ∈ runGeometryCells (actualOwnerIndexDomain F x R phase owner) := by
    rw [hoff, add_zero] at hzeroI
    exact hzeroI
  have hzeroCube : (0 : Site 4) ∈ latticeCube 4 1 := (mem_latticeCube 0).mpr (by intro i; simp)
  have hProfile : T.lower ∈ ownerProfileOrigins (actualOwnerIndexDomain F x R phase owner) := by
    simpa only [add_zero] using mem_ownerProfileOrigins (actualOwnerIndexDomain F x R phase owner) hlowerI hzeroCube
  intro B hB
  obtain ⟨s, hs, hnear⟩ := nearbyAssignedBoxes_site_witness F x 3 T.family.origin hB
  have hn : CoordinateDistLE reach s (periodicGridAnchor R phase T.lower) := by
    rw [← T.origin_eq]
    exact hnear.mono hreach
  have hm := actualWitnessChart_complete (F.boxAt x) R phase reach
    (ownerProfileOrigins (actualOwnerIndexDomain F x R phase owner)) hProfile hn
  simpa only [hs] using hm

/-- Actual bounded cores retain their fixed old endpoint margins against
every endpoint in the atlas used for later owner-stratum refinement. -/
theorem actual_selected_core_endpoint_avoidance
    {nearFactor gap reach margin meshBound M base h0 padding : ℕ}
    (F : RegulatedFaceFamily 4 nearFactor gap) (x : FreeBinaryShift 4)
    (R : Box 4) (phase : Offset R)
    (hexcl : MarkedPlaneExclusion (MacroGridFaceMarked (F.boxAt x) R phase reach margin))
    (owner : Site 4) (q : LocalClassIndex F x R phase reach margin owner)
    (hmesh : ∀ i, (R i : ℕ) ≤ meshBound) (hscale : meshBound ≤ F.scale)
    (hreach : 7 * F.scale ≤ reach) (hmarginScale : margin ≤ F.scale)
    (template : VariableRunTemplate
      (localCatalogueFamily F x R phase reach margin hexcl owner q).family M base h0)
    (hpad : padding ≤ h0) (hmargin : padding ≤ margin) :
    let B := runGeometryBox
      (localCatalogueFamily F x R phase reach margin hexcl owner q).family.origin template.core
    ∀ i level, level ∈ actualEndpointLevels F x 3 B.lower i →
      (padding : ℤ) ≤ |B.lower i - level| ∧ (padding : ℤ) ≤ |B.upper i - level| := by
  apply (localCatalogueFamily F x R phase reach margin hexcl owner q).compact_core_actual_endpoint_avoidance owner
    (actual_local_family_owner_anchors F x R phase hexcl owner q)
    (actual_local_family_chart_contains_nearby F x R phase hexcl owner q (by omega))
    hmesh hscale hreach (by have hs := F.scale_pos; omega) template hpad hmargin

/-- The actual crossing set itself selects its cut planes. Free directions
need no actual junction plane near the compact carrier. -/
theorem exists_actual_core_placement_of_endpoint_padding
    {nearFactor gap padding extent slots pitch clearance M : ℕ}
    (F : RegulatedFaceFamily 4 nearFactor gap) (x : FreeBinaryShift 4)
    (B : HalfOpenLatticeBox 4) (S : ActualAtomicStratum F x B (actualCoreCuts F x B))
    (hnear : 6 ≤ nearFactor) (hM : 0 < M)
    (hwidth : ∀ i, (padding : ℤ) ≤ B.upper i - B.lower i)
    (hbound : ∀ i, B.upper i - B.lower i ≤ (extent : ℤ))
    (havoid : ∀ i level, level ∈ actualEndpointLevels F x 3 B.lower i →
      (padding : ℤ) ≤ |B.lower i - level| ∧ (padding : ℤ) ≤ |B.upper i - level|)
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
  have hPad := S.source_endpoints_padded_of_avoidance hwidth havoid
  apply exists_protectedCoreRelocation M hM B S.box (actualCorePaletteBase S junction)
    (actualCoreCuts F x B) extent pitch clearance padding slot.val (fun _ => true)
    S.nested hPad (Nat.cast_nonneg _)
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

def ProtectedCoreRelocation.toActualProtectedPositivePacket_of_cut_levels
    {nearFactor gap M extent pitch clearance padding slot : ℕ}
    {F : RegulatedFaceFamily 4 nearFactor gap} {x : FreeBinaryShift 4} {P : Finset (Box 4)}
    {B : HalfOpenLatticeBox 4} {cuts : Finset (Fin 4)}
    (S : ActualAtomicStratum F x B cuts) (junction : Site 4)
    (T : ProtectedCoreRelocation M B S.box (actualCorePaletteBase S junction)
      extent pitch clearance padding cuts slot)
    (hplane : ∀ i ∈ cuts, junction i ∈ actualEndpointLevels F x 3 B.lower i)
    (hTile : FiniteRegionTiling P (runGeometryCells B)) :
    ActualProtectedPositivePacket F x P 3 3 extent pitch clearance B.lower slot (.core cuts) where
  center := actualCorePaletteBase S junction
  packet := T.toProtectedPositivePacket hTile
  levels i := by
    by_cases hi : i ∈ cuts
    · simpa only [actualCorePaletteBase, if_pos hi] using hplane i hi
    · simpa only [actualCorePaletteBase, if_neg hi] using (S.free_atom i hi).lower_mem
  near _ z hz := by
    apply S.near z
    intro i
    have hn := T.nested i
    exact ⟨hn.1.trans (hz i).1, (hz i).2.trans_le hn.2.2⟩

end ContinuousRectangleTilings
