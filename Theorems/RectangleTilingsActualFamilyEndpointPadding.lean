import Theorems.RectangleTilingsCompactEndpointPadding

/-!
# Actual endpoint padding of compressed aligned families

Both outer endpoints of an aligned family come from completed grid-class
boundaries. Their witnesses are controlled by the real common owner domain.
Incidence refinement then protects the internal bounded-core endpoint.
-/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

open scoped Classical

def AlignedAnchorClass.lastAxisIndex {d : ℕ} (C : AlignedAnchorClass d) (i : Fin d) : Offset C.count :=
  Function.update C.zeroIndex i ⟨(C.count i : ℕ) - 1,
    Nat.sub_lt (show 0 < (C.count i : ℕ) from (C.count i).property) (by decide)⟩

theorem AlignedAnchorClass.lastAxisIndex_upper {d : ℕ} (C : AlignedAnchorClass d) (i : Fin d) :
    (C.copyBox (C.lastAxisIndex i)).upper i = C.assembledBox.upper i := by
  have he := C.indexStep_eq_fringe (C.lastAxisIndex i) i
  change C.origin i + (((C.lastAxisIndex i) i).val : ℤ) * (C.step i : ℤ) + (C.fringe i : ℤ) =
    C.origin i + (((C.fringe i : ℕ) * (C.count i : ℕ) : ℕ) : ℤ)
  rw [he]
  simp only [lastAxisIndex, Function.update_self, Nat.cast_mul]
  have hn : (((C.count i : ℕ) - 1 : ℕ) : ℤ) = (C.count i : ℤ) - 1 := by
    have hp : 0 < (C.count i : ℕ) := (C.count i).property
    have hcast := congrArg (fun n : ℕ => (n : ℤ)) (Nat.sub_add_cancel (show 1 ≤ (C.count i : ℕ) by omega))
    simp only [Nat.cast_add, Nat.cast_one] at hcast
    omega
  rw [hn]
  ring

theorem ActualAlignedFiber.grid_anchors_near_origin {d nearFactor gap reach margin : ℕ}
    {F : RegulatedFaceFamily d nearFactor gap} {x : FreeBinaryShift d}
    {R : Box d} {phase : Offset R} {S : Finset (Site d)} {chart : Finset (HalfOpenLatticeBox d)}
    (T : ActualAlignedFiber (MacroGridFaceMarked (F.boxAt x) R phase reach margin) R phase S chart)
    (owner : Site d)
    (howner : ∀ t : Offset T.family.count,
      periodicGridAnchor R phase (T.lower + offsetVector t) ∈ (F.boxAt x owner).cells)
    (t : Offset T.family.count) :
    CoordinateDistLE (3 * F.scale) (periodicGridAnchor R phase (T.lower + offsetVector t)) T.family.origin := by
  have hzero := howner T.family.zeroIndex
  have horigin : periodicGridAnchor R phase (T.lower + offsetVector T.family.zeroIndex) = T.family.origin := by
    rw [T.origin_eq]
    congr 1
    funext i
    simp [offsetVector, AlignedAnchorClass.zeroIndex]
  rw [horigin] at hzero
  intro i
  have ht := howner t i
  have hz := hzero i
  have hw := (F.boxAt_width x owner i).2
  rw [abs_le]
  change -(3 * (F.scale : ℤ)) ≤ _ ∧ _ ≤ 3 * (F.scale : ℤ)
  constructor <;> omega

theorem ActualAlignedFiber.boundary_grid_anchor_near_origin {d nearFactor gap reach margin meshBound : ℕ}
    {F : RegulatedFaceFamily d nearFactor gap} {x : FreeBinaryShift d}
    {R : Box d} {phase : Offset R} {S : Finset (Site d)} {chart : Finset (HalfOpenLatticeBox d)}
    (T : ActualAlignedFiber (MacroGridFaceMarked (F.boxAt x) R phase reach margin) R phase S chart)
    (owner : Site d)
    (howner : ∀ t : Offset T.family.count,
      periodicGridAnchor R phase (T.lower + offsetVector t) ∈ (F.boxAt x owner).cells)
    (hmesh : ∀ i, (R i : ℕ) ≤ meshBound) (hscale : meshBound ≤ F.scale)
    (t : Offset T.family.count) (i : Fin d) (upper : Bool) :
    let B := macroIndexBlockTranslate (T.lower + offsetVector t) T.shape
    let u := if upper then macroUpperBoundaryOrigin B i else macroLowerBoundaryOrigin B i
    CoordinateDistLE (4 * F.scale) (periodicGridAnchor R phase u) T.family.origin := by
  dsimp only
  let B := macroIndexBlockTranslate (T.lower + offsetVector t) T.shape
  let u := if upper then macroUpperBoundaryOrigin B i else macroLowerBoundaryOrigin B i
  have hvalid := (T.copy_class t (T.lower + offsetVector t)).mpr (MacroMergeEquivalent.refl _ _)
  have hindex : CoordinateDistLE 1 u (T.lower + offsetVector t) := by
    intro j
    have hs := T.shape_width j
    have hl : T.shape.lower j = 0 := by simpa only [Pi.zero_apply] using congrFun T.shape_lower j
    have hv := hvalid j
    simp only [macroIndexBlockTranslate, Pi.add_apply] at hv
    rw [hl] at hs hv
    by_cases hj : j = i
    · subst j
      cases upper <;>
        simp only [u, B, Bool.false_eq_true, if_false, if_true, macroUpperBoundaryOrigin,
          macroLowerBoundaryOrigin, Function.update_self, macroIndexBlockTranslate] at * <;>
        simp only [Pi.add_apply, hl, add_zero] at * <;>
        rw [abs_le] <;> constructor <;> omega
    · cases upper <;>
        simp only [u, B, Bool.false_eq_true, if_false, if_true, macroUpperBoundaryOrigin,
          macroLowerBoundaryOrigin, Function.update_of_ne hj, macroIndexBlockTranslate] <;>
        simp only [Pi.add_apply, hl, add_zero] <;>
        rw [abs_le] <;> constructor <;> omega
  have hphysical := periodicGridAnchor_distance R phase hmesh hindex
  have hnear := hphysical.triangle (T.grid_anchors_near_origin owner howner t)
  exact hnear.mono (by nlinarith)

theorem ActualAlignedFiber.assembled_endpoints_avoid_actual_levels
    {d nearFactor gap reach margin meshBound : ℕ}
    {F : RegulatedFaceFamily d nearFactor gap} {x : FreeBinaryShift d}
    {R : Box d} {phase : Offset R} {S : Finset (Site d)} {chart : Finset (HalfOpenLatticeBox d)}
    (T : ActualAlignedFiber (MacroGridFaceMarked (F.boxAt x) R phase reach margin) R phase S chart)
    (owner : Site d)
    (howner : ∀ t : Offset T.family.count,
      periodicGridAnchor R phase (T.lower + offsetVector t) ∈ (F.boxAt x owner).cells)
    (hmesh : ∀ i, (R i : ℕ) ≤ meshBound) (hscale : meshBound ≤ F.scale)
    (hreach : 7 * F.scale ≤ reach) (hnormal : margin + meshBound + 1 ≤ reach) :
    ∀ i level, level ∈ actualEndpointLevels F x 3 T.family.origin i →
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

/-- This is padding of the genuine selected bounded core against every
actual nearby endpoint, including tangentially irrelevant chart levels. -/
theorem ActualAlignedFiber.compact_core_actual_endpoint_avoidance
    {nearFactor gap reach margin meshBound M base h0 padding : ℕ}
    {F : RegulatedFaceFamily 4 nearFactor gap} {x : FreeBinaryShift 4}
    {R : Box 4} {phase : Offset R} {S : Finset (Site 4)} {chart : Finset (HalfOpenLatticeBox 4)}
    (T : ActualAlignedFiber (MacroGridFaceMarked (F.boxAt x) R phase reach margin) R phase S chart)
    (owner : Site 4)
    (howner : ∀ t : Offset T.family.count,
      periodicGridAnchor R phase (T.lower + offsetVector t) ∈ (F.boxAt x owner).cells)
    (hchart : nearbyAssignedBoxes F x 3 T.family.origin ⊆ chart)
    (hmesh : ∀ i, (R i : ℕ) ≤ meshBound) (hscale : meshBound ≤ F.scale)
    (hreach : 7 * F.scale ≤ reach) (hnormal : margin + meshBound + 1 ≤ reach)
    (template : VariableRunTemplate T.family M base h0) (hpad : padding ≤ h0) (hmargin : padding ≤ margin) :
    ∀ i level, level ∈ actualEndpointLevels F x 3 T.family.origin i →
      (padding : ℤ) ≤ |(runGeometryBox T.family.origin template.core).lower i - level| ∧
        (padding : ℤ) ≤ |(runGeometryBox T.family.origin template.core).upper i - level| := by
  have houter := T.assembled_endpoints_avoid_actual_levels owner howner hmesh hscale hreach hnormal
  apply template.core_endpoint_avoidance (fun i => actualEndpointLevels F x 3 T.family.origin i) hpad
  · intro i level hl
    have hp : (padding : ℤ) ≤ margin := by exact_mod_cast hmargin
    exact hp.trans (houter i level hl).1.le
  · intro i _ level hl
    have hp : (padding : ℤ) ≤ margin := by exact_mod_cast hmargin
    exact hp.trans (houter i level hl).2.le
  · intro i hi level hl
    obtain ⟨D, hD, hlevel⟩ := (mem_actualEndpointLevels F x 3 T.family.origin i level).mp hl
    have href := T.family.refinesIncidence_of_chart T.refinement (hchart hD)
    have hcount := template.active_variable i hi
    rcases hlevel with he | he
    · have h := T.family.variable_axis_endpoint_outside D href i hcount false
      simp only [Bool.false_eq_true, if_false] at h
      exact h.imp (fun h => by omega) (fun h => by omega)
    · have h := T.family.variable_axis_endpoint_outside D href i hcount true
      simp only [if_true] at h
      exact h.imp (fun h => by omega) (fun h => by omega)

end ContinuousRectangleTilings
