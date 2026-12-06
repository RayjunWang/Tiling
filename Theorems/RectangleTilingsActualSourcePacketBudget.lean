import Theorems.RectangleTilingsActualJointFamilyMerging

/-!
# Explicit numerical budgets and actual outer-color pullback

These are scalar room/guard inequalities only. They contain no packet
positions, source geometry, tilings or supplied family placements.
-/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

open scoped Classical

def actualSourcePacketExtent (terminal g0 a width collar : ℕ) : ℕ :=
  max (width + 2 * collar) (a * augmentedRoutingPeriod g0 terminal)

structure ActualSourcePacketBudget (nearFactor gap terminal g0 a width collar Kcompact Krun colors pitch clearance G B0 : ℕ) : Prop where
  near : 40 ≤ nearFactor
  inverse : 2 * (collar + a) + width ≤ gap
  clear : actualSourcePacketExtent terminal g0 a width collar + G ≤ clearance
  budget : actualSourcePacketExtent terminal g0 a width collar + G +
    2 * paletteTubeRadius colors (3 * pitch) clearance ≤ gap
  room : ((width + 2 * collar : ℕ) : ℤ) + (augmentedRoutingPeriod g0 terminal : ℤ) + (a : ℤ) ≤ pitch
  compact_pitch : (Kcompact : ℤ) * (positiveFacePacketPitch (augmentedRoutingPeriod g0 terminal) a G : ℤ) ≤ pitch
  run_pitch : (Krun : ℤ) * (positiveFacePacketPitch (augmentedRoutingPeriod g0 terminal) a G : ℤ) ≤ pitch
  core_bound : width + 2 * collar ≤ B0
  run_bound : 2 * (a * augmentedRoutingPeriod g0 terminal) ≤ B0
  medium : g0 ≤ G
  guard : G ≤ pitch

theorem paletteTubeRadius_three_colors (colors pitch clearance : ℕ) :
    paletteTubeRadius (3 * colors) pitch clearance = paletteTubeRadius colors (3 * pitch) clearance := by
  unfold paletteTubeRadius
  ring

namespace ActualSourcePacketBudget

variable {nearFactor gap terminal g0 a width collar Kcompact Krun colors pitch clearance G B0 : ℕ}
    (T : ActualSourcePacketBudget nearFactor gap terminal g0 a width collar Kcompact Krun colors pitch clearance G B0)

include T

theorem family_budget : actualSourcePacketExtent terminal g0 a width collar +
    2 * paletteTubeRadius (3 * colors) pitch clearance ≤ gap := by
  rw [paletteTubeRadius_three_colors]
  have h := T.budget
  omega

theorem extent_clear : actualSourcePacketExtent terminal g0 a width collar ≤ clearance := by
  have h := T.clear
  omega

theorem medium_clear : G ≤ clearance := by
  have h := T.clear
  omega

theorem run_small : a * augmentedRoutingPeriod g0 terminal ≤ gap := by
  have h := T.budget
  have he := le_max_right (width + 2 * collar) (a * augmentedRoutingPeriod g0 terminal)
  change a * augmentedRoutingPeriod g0 terminal ≤ actualSourcePacketExtent terminal g0 a width collar at he
  omega

theorem run_room : 2 * clearance + (3 * colors) * pitch ≤ gap := by
  have h := T.family_budget
  unfold paletteTubeRadius at h
  omega

theorem cut : actualSourcePacketExtent terminal g0 a width collar + G ≤ gap := by
  have h := T.budget
  omega

theorem run_cut : a * augmentedRoutingPeriod g0 terminal + G ≤ gap := by
  have h := T.cut
  have he := le_max_right (width + 2 * collar) (a * augmentedRoutingPeriod g0 terminal)
  change a * augmentedRoutingPeriod g0 terminal ≤ actualSourcePacketExtent terminal g0 a width collar at he
  omega

theorem lane_gap : paletteTubeRadius (3 * colors) pitch clearance + G ≤ gap := by
  rw [paletteTubeRadius_three_colors]
  have h := T.budget
  omega

end ActualSourcePacketBudget

theorem actualSourcePotentialPacketRequests_tag_mem
    {I : Type*} [Fintype I] {nearFactor gap reach components : ℕ}
    (F : RegulatedFaceFamily 4 nearFactor gap) (boxes : I → Box 4) (margin : ℕ)
    (x : FreeBinaryShift 4) (p : Site 4) (tag : I) {k : ℕ}
    (hk : k ∈ jointPalettePotentialRequests F (boxes tag) reach margin components (actualCoarseChartBound 4 3) x p) :
    taggedRunRequestCode (Fintype.equivFin I tag) k ∈
      actualSourcePotentialPacketRequests (reach := reach) F boxes margin x p components :=
  Finset.mem_biUnion.mpr ⟨tag, Finset.mem_univ _, Finset.mem_image.mpr ⟨k, hk, rfl⟩⟩

theorem actualSourceInnerColor_bound
    {I : Type*} [Fintype I] {nearFactor gap reach components colors : ℕ}
    (F : RegulatedFaceFamily 4 nearFactor gap) (boxes : I → Box 4) (margin : ℕ)
    (x : FreeBinaryShift 4) (p : Site 4) (color : ℕ → ℕ)
    (hbound : ∀ k ∈ actualSourcePotentialPacketRequests (reach := reach) F boxes margin x p components, color k < colors)
    (tag : I) : ∀ k ∈ jointPalettePotentialRequests F (boxes tag) reach margin components (actualCoarseChartBound 4 3) x p,
      color (taggedRunRequestCode (Fintype.equivFin I tag) k) < colors := by
  intro k hk
  exact hbound _ (actualSourcePotentialPacketRequests_tag_mem F boxes margin x p tag hk)

theorem actualSourceInnerColor_injective
    {I : Type*} [Fintype I] {nearFactor gap reach components : ℕ}
    (F : RegulatedFaceFamily 4 nearFactor gap) (boxes : I → Box 4) (margin : ℕ)
    (x : FreeBinaryShift 4) (p : Site 4) (color : ℕ → ℕ)
    (hinj : Set.InjOn color (actualSourcePotentialPacketRequests (reach := reach) F boxes margin x p components : Set ℕ))
    (tag : I) : Set.InjOn (fun k => color (taggedRunRequestCode (Fintype.equivFin I tag) k))
      (jointPalettePotentialRequests F (boxes tag) reach margin components (actualCoarseChartBound 4 3) x p : Set ℕ) := by
  intro k hk l hl he
  have h := hinj (actualSourcePotentialPacketRequests_tag_mem F boxes margin x p tag hk)
    (actualSourcePotentialPacketRequests_tag_mem F boxes margin x p tag hl) he
  have hh : (Fintype.equivFin I tag, k) = (Fintype.equivFin I tag, l) := Encodable.encode_injective h
  exact congrArg Prod.snd hh

end ContinuousRectangleTilings
