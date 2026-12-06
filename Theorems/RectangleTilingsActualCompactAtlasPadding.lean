import Theorems.RectangleTilingsActualCompactReduction

/-!
# Enlarged actual endpoint atlases for compact inverse components

The atlas radius is explicit. In particular radius five covers the radius
three atlas of every compact inverse component, whose corner moves at most
two coarse scales from the original core. Marking reach nine scales sees
all endpoint planes used by that enlarged atlas.
-/

set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section

namespace ContinuousRectangleTilings

open scoped Classical

theorem actual_local_family_chart_contains_atlas {nearFactor gap reach margin A : ℕ}
    (F : RegulatedFaceFamily 4 nearFactor gap) (x : FreeBinaryShift 4)
    (R : Box 4) (phase : Offset R)
    (hexcl : MarkedPlaneExclusion (MacroGridFaceMarked (F.boxAt x) R phase reach margin))
    (owner : Site 4) (q : LocalClassIndex F x R phase reach margin owner)
    (hreach : A * F.scale ≤ reach) :
    nearbyAssignedBoxes F x A (localCatalogueFamily F x R phase reach margin hexcl owner q).family.origin ⊆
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
  obtain ⟨s, hs, hnear⟩ := nearbyAssignedBoxes_site_witness F x A T.family.origin hB
  have hn : CoordinateDistLE reach s (periodicGridAnchor R phase T.lower) := by
    rw [← T.origin_eq]
    exact hnear.mono hreach
  have hm := actualWitnessChart_complete (F.boxAt x) R phase reach
    (ownerProfileOrigins (actualOwnerIndexDomain F x R phase owner)) hProfile hn
  simpa only [hs] using hm

theorem ActualAlignedFiber.assembled_endpoints_avoid_atlas
    {d nearFactor gap reach margin meshBound A : ℕ}
    {F : RegulatedFaceFamily d nearFactor gap} {x : FreeBinaryShift d}
    {R : Box d} {phase : Offset R} {S : Finset (Site d)} {chart : Finset (HalfOpenLatticeBox d)}
    (T : ActualAlignedFiber (MacroGridFaceMarked (F.boxAt x) R phase reach margin) R phase S chart)
    (owner : Site d)
    (howner : ∀ t : Offset T.family.count,
      periodicGridAnchor R phase (T.lower + offsetVector t) ∈ (F.boxAt x owner).cells)
    (hmesh : ∀ i, (R i : ℕ) ≤ meshBound) (hscale : meshBound ≤ F.scale)
    (hreach : (A + 4) * F.scale ≤ reach) (hnormal : margin + meshBound + 1 ≤ reach) :
    ∀ i level, level ∈ actualEndpointLevels F x A T.family.origin i →
      (margin : ℤ) < |T.family.origin i - level| ∧
        (margin : ℤ) < |T.family.assembledBox.upper i - level| := by
  intro i level hlevel
  have boundary (t : Offset T.family.count) (upper : Bool) :
      (margin : ℤ) < |level - (if upper then (T.family.copyBox t).upper i else (T.family.copyBox t).lower i)| := by
    let B := macroIndexBlockTranslate (T.lower + offsetVector t) T.shape
    let u := if upper then macroUpperBoundaryOrigin B i else macroLowerBoundaryOrigin B i
    have hunmarked : ¬ MacroGridFaceMarked (F.boxAt x) R phase reach margin u i := by
      cases upper
      · exact macro_final_block_lower_boundary_unmarked (T.copy_class t) i
      · exact macro_final_block_upper_boundary_unmarked (T.copy_class t) i
    have hanchor := T.boundary_grid_anchor_near_origin owner howner hmesh hscale t i upper
    have hfar := actual_unmarked_grid_plane_far F x R phase u T.family.origin i hmesh
      hanchor hreach hnormal hunmarked hlevel
    rw [T.copy_box t]
    cases upper
    · simpa only [u, B, Bool.false_eq_true, if_false, macro_lower_boundary_plane] using hfar
    · simpa only [u, B, if_true, macro_upper_boundary_plane] using hfar
  have hlo := boundary T.family.zeroIndex false
  have hup := boundary (T.family.lastAxisIndex i) true
  simp only [Bool.false_eq_true, if_false, AlignedAnchorClass.copyBox, runGeometryBox,
    AlignedAnchorClass.copyAnchor, AlignedAnchorClass.zeroIndex,
    Int.natCast_zero, zero_mul, add_zero] at hlo
  simp only [if_true, AlignedAnchorClass.lastAxisIndex_upper] at hup
  exact ⟨by simpa only [abs_sub_comm] using hlo, by simpa only [abs_sub_comm] using hup⟩

theorem ActualAlignedFiber.compact_core_avoid_atlas
    {nearFactor gap reach margin meshBound M base h0 padding A : ℕ}
    {F : RegulatedFaceFamily 4 nearFactor gap} {x : FreeBinaryShift 4}
    {R : Box 4} {phase : Offset R} {S : Finset (Site 4)} {chart : Finset (HalfOpenLatticeBox 4)}
    (T : ActualAlignedFiber (MacroGridFaceMarked (F.boxAt x) R phase reach margin) R phase S chart)
    (owner : Site 4)
    (howner : ∀ t : Offset T.family.count,
      periodicGridAnchor R phase (T.lower + offsetVector t) ∈ (F.boxAt x owner).cells)
    (hchart : nearbyAssignedBoxes F x A T.family.origin ⊆ chart)
    (hmesh : ∀ i, (R i : ℕ) ≤ meshBound) (hscale : meshBound ≤ F.scale)
    (hreach : (A + 4) * F.scale ≤ reach) (hnormal : margin + meshBound + 1 ≤ reach)
    (template : VariableRunTemplate T.family M base h0) (hpad : padding ≤ h0) (hmargin : padding ≤ margin) :
    ∀ i level, level ∈ actualEndpointLevels F x A T.family.origin i →
      (padding : ℤ) ≤ |(runGeometryBox T.family.origin template.core).lower i - level| ∧
        (padding : ℤ) ≤ |(runGeometryBox T.family.origin template.core).upper i - level| := by
  have houter := T.assembled_endpoints_avoid_atlas owner howner hmesh hscale hreach hnormal
  apply template.core_endpoint_avoidance (fun i => actualEndpointLevels F x A T.family.origin i) hpad
  · intro i level hl
    have hp : (padding : ℤ) ≤ margin := by exact_mod_cast hmargin
    exact hp.trans (houter i level hl).1.le
  · intro i _ level hl
    have hp : (padding : ℤ) ≤ margin := by exact_mod_cast hmargin
    exact hp.trans (houter i level hl).2.le
  · intro i hi level hl
    obtain ⟨D, hD, hlevel⟩ := (mem_actualEndpointLevels F x A T.family.origin i level).mp hl
    have href := T.family.refinesIncidence_of_chart T.refinement (hchart hD)
    have hcount := template.active_variable i hi
    rcases hlevel with he | he
    · have h := T.family.variable_axis_endpoint_outside D href i hcount false
      simp only [Bool.false_eq_true, if_false] at h
      exact h.imp (fun h => by omega) (fun h => by omega)
    · have h := T.family.variable_axis_endpoint_outside D href i hcount true
      simp only [if_true] at h
      exact h.imp (fun h => by omega) (fun h => by omega)

theorem actual_selected_core_avoid_atlas
    {nearFactor gap reach margin meshBound M base h0 padding A : ℕ}
    (F : RegulatedFaceFamily 4 nearFactor gap) (x : FreeBinaryShift 4)
    (R : Box 4) (phase : Offset R)
    (hexcl : MarkedPlaneExclusion (MacroGridFaceMarked (F.boxAt x) R phase reach margin))
    (owner : Site 4) (q : LocalClassIndex F x R phase reach margin owner)
    (hmesh : ∀ i, (R i : ℕ) ≤ meshBound) (hscale : meshBound ≤ F.scale)
    (hreach : (A + 4) * F.scale ≤ reach) (hmarginScale : margin ≤ F.scale)
    (template : VariableRunTemplate
      (localCatalogueFamily F x R phase reach margin hexcl owner q).family M base h0)
    (hpad : padding ≤ h0) (hmargin : padding ≤ margin) :
    let B := runGeometryBox
      (localCatalogueFamily F x R phase reach margin hexcl owner q).family.origin template.core
    ∀ i level, level ∈ actualEndpointLevels F x A B.lower i →
      (padding : ℤ) ≤ |B.lower i - level| ∧ (padding : ℤ) ≤ |B.upper i - level| := by
  apply (localCatalogueFamily F x R phase reach margin hexcl owner q).compact_core_avoid_atlas owner
    (actual_local_family_owner_anchors F x R phase hexcl owner q)
    (actual_local_family_chart_contains_atlas F x R phase hexcl owner q (by nlinarith))
    hmesh hscale hreach (by have hs := F.scale_pos; nlinarith) template hpad hmargin

/-- Each inverse component's complete radius-three atlas is contained in
the radius-five source atlas; this is derived from its literal collar. -/
theorem compactComponent_atlas_subset {nearFactor gap width : ℕ}
    (F : RegulatedFaceFamily 4 nearFactor gap) (x : FreeBinaryShift 4)
    (C B : HalfOpenLatticeBox 4) (collar : ℤ) (hc : 0 ≤ collar)
    (hwidth : ∀ i, C.upper i - C.lower i ≤ (width : ℤ))
    (hbudget : (width : ℤ) + collar ≤ (gap : ℤ))
    (hn : B.IsNestedIn (compactPacketWorkBox C collar)) (i : Fin 4) :
    actualEndpointLevels F x 3 B.lower i ⊆ actualEndpointLevels F x 5 C.lower i :=
  actualEndpointLevels_recenter F x B.lower C.lower
    (compactPacketComponent_lower_near_core F C B width collar hc hwidth hbudget hn) i

end ContinuousRectangleTilings
