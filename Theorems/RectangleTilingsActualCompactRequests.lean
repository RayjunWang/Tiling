import Theorems.RectangleTilingsActualPaletteCapacity
import Theorems.RectangleTilingsActiveRunRequestIdentity

/-!
# Actual compact sources and jointly indexed palette requests

Every selected compact core has a real incoming class code at the owner of
its literal lower corner. Finite decorations retain compact-component,
axis, endpoint and both directed edge indices. The original-run requests
use their own disjoint decoration. The potential family is allowed to
contain inactive codes; its actual density and continuous coloring remain
uniformly bounded.
-/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

open scoped BigOperators Topology Classical

theorem AlignedAnchorClass.origin_mem_assembledBox {d : ℕ} (C : AlignedAnchorClass d) :
    C.origin ∈ C.assembledBox.cells := by
  intro i
  change C.origin i ≤ C.origin i ∧ C.origin i <
    C.origin i + (((C.fringe i : ℕ) * (C.count i : ℕ) : ℕ) : ℤ)
  have hp : (0 : ℤ) < (((C.fringe i : ℕ) * (C.count i : ℕ) : ℕ) : ℤ) := by
    exact_mod_cast Nat.mul_pos (C.fringe i).property (C.count i).property
  exact ⟨le_rfl, by omega⟩

/-- The compact lower-corner owner is a literal owner slot of the selected
whole class, even when every original long tail is absent. -/
theorem WholeClassRunTuple.coreOwner_mem_actual_class_slots
    {nearFactor gap reach : ℕ} {P : Finset (Box 4)} {R : Box 4} {M base h0 A window N : ℕ}
    (data : WholeClassRunTuple P R M base h0 A window N)
    (F : RegulatedFaceFamily 4 nearFactor gap) (margin : ℕ)
    (hexcl : ∀ x phase, MarkedPlaneExclusion (MacroGridFaceMarked (F.boxAt x) R phase reach margin))
    (x : FreeBinaryShift 4) (source : Site 4)
    (phase : Offset R) (label : ActualOwnerJointLabel F x R phase reach margin source)
    (hfamily : (localCatalogueFamily F x R phase reach margin (hexcl x phase) source label).family =
      data.family.translate source) :
    F.boxAt x (source + data.family.origin) ∈ actualCarrierSlots F x
      (runGeometryCells (localCatalogueFamily F x R phase reach margin (hexcl x phase) source label).family.assembledBox) := by
  have hz := (data.family.translate source).origin_mem_assembledBox
  rw [← hfamily] at hz
  have horigin := congrArg AlignedAnchorClass.origin hfamily
  rw [horigin] at hz
  exact Finset.mem_image.mpr ⟨source + data.family.origin, (mem_runGeometryCells _ _).mpr hz, rfl⟩

theorem WholeClassRunTuple.exists_actual_incoming_core_encoding
    {nearFactor gap meshBound reach : ℕ} {P : Finset (Box 4)} {R : Box 4} {M base h0 A window N : ℕ}
    (data : WholeClassRunTuple P R M base h0 A window N)
    (F : RegulatedFaceFamily 4 nearFactor gap) (margin : ℕ)
    (hexcl : ∀ x phase, MarkedPlaneExclusion (MacroGridFaceMarked (F.boxAt x) R phase reach margin))
    (hmesh : ∀ j, (R j : ℕ) ≤ meshBound) (hreach : 2 * meshBound ≤ reach)
    (hscale : ∀ j, (R j : ℕ) ≤ F.scale)
    (x : FreeBinaryShift 4) (source : Site 4) (hcanonical : (F.boxAt x source).lower = source)
    (hreal : data.IsRealized F margin hexcl x source) :
    let owner := F.boxAt x (source + data.family.origin)
    ∃ phase : Offset R, ∃ label : IncomingRunTransferLabel F x R phase reach margin owner.lower,
      relativeRunPhase R phase source = data.phase ∧
      label.1.1.val = F.boxAt x source ∧ jointLabelRankCode label.1.2.1.val = data.rank ∧
      label.1.2.2.1.val = owner ∧ label.1.2.2.2 = 0 ∧ label.2.val = owner ∧
      allPhaseIncomingRunCode F x R reach margin owner.lower ⟨phase, label⟩ ∈
        actualRunCandidateCodes F R reach margin x owner.lower := by
  dsimp only
  obtain ⟨phase, joint, hphase, hrank, hfamily⟩ := hreal.1
  let owner := F.boxAt x (source + data.family.origin)
  have hslot := data.coreOwner_mem_actual_class_slots F margin hexcl x source phase joint hfamily
  have hchart : owner ∈ localWitnessBoxes F x R phase reach source :=
    localCatalogueFamily_slots_subset F x R phase reach margin (hexcl x phase) source joint
      hmesh hreach hslot
  have hsource := actual_class_owner_incoming_chart F x R phase margin (hexcl x phase)
    source joint hscale hslot
  let sourceBox : HalfOpenLatticeBox 4 := ⟨source, (F.boxAt x source).upper⟩
  have hsourceBox : sourceBox = F.boxAt x source := HalfOpenLatticeBox.ext hcanonical.symm rfl
  have hsourceMem : sourceBox ∈ nearbyAssignedBoxes F x 5 owner.lower := by
    rw [hsourceBox]
    exact hsource
  let label : IncomingRunTransferLabel F x R phase reach margin owner.lower :=
    ⟨⟨⟨sourceBox, hsourceMem⟩, joint, ⟨owner, hchart⟩, 0⟩, ⟨owner, hchart⟩⟩
  have href : F.boxAt x owner.lower = owner := assignedBox_lower_reference F x ⟨_, rfl⟩
  have htarget : (F.boxAt x owner.lower).lower = owner.lower := by rw [href]
  refine ⟨phase, label, hphase, hsourceBox, hrank, rfl, rfl, rfl, ?_⟩
  unfold actualRunCandidateCodes
  rw [if_pos htarget]
  exact Finset.mem_image.mpr ⟨⟨phase, label⟩, by simp, rfl⟩

/-- The summands are compact components, original run requests, and signed
endpoint corrections with both directed vertex indices. -/
abbrev JointPaletteDecoration (components vertices : ℕ) :=
  Fin components ⊕ (Unit ⊕ (Fin components × Fin 4 × Bool × Fin vertices × Fin vertices))

def decoratedPaletteCode {components vertices : ℕ} (code : ℕ)
    (decoration : JointPaletteDecoration components vertices) : ℕ :=
  Encodable.encode (code, decoration)

theorem decoratedPaletteCode_injective {components vertices : ℕ} :
    Function.Injective (fun p : ℕ × JointPaletteDecoration components vertices =>
      decoratedPaletteCode p.1 p.2) := by
  intro a b h
  exact Encodable.encode_injective h

def jointPalettePotentialRequests {nearFactor gap : ℕ} (F : RegulatedFaceFamily 4 nearFactor gap)
    (R : Box 4) (reach margin components vertices : ℕ) (x : FreeBinaryShift 4) (anchor : Site 4) : Finset ℕ :=
  (actualRunCandidateCodes F R reach margin x anchor).biUnion (fun code =>
    (Finset.univ : Finset (JointPaletteDecoration components vertices)).image (decoratedPaletteCode code))

theorem mem_jointPalettePotentialRequests {nearFactor gap components vertices : ℕ}
    (F : RegulatedFaceFamily 4 nearFactor gap) (R : Box 4) (reach margin : ℕ)
    (x : FreeBinaryShift 4) (anchor : Site 4) {code : ℕ}
    (hcode : code ∈ actualRunCandidateCodes F R reach margin x anchor)
    (decoration : JointPaletteDecoration components vertices) :
    decoratedPaletteCode code decoration ∈ jointPalettePotentialRequests F R reach margin components vertices x anchor :=
  Finset.mem_biUnion.mpr ⟨code, hcode, Finset.mem_image.mpr ⟨decoration, Finset.mem_univ _, rfl⟩⟩

theorem jointPaletteDecoration_card (components vertices : ℕ) :
    Fintype.card (JointPaletteDecoration components vertices) =
      components + 1 + 8 * components * vertices ^ 2 := by
  simp only [JointPaletteDecoration, Fintype.card_sum, Fintype.card_fin, Fintype.card_unit,
    Fintype.card_prod, Fintype.card_bool]
  ring

theorem jointPalettePotentialRequests_card_le {nearFactor gap components vertices A : ℕ}
    (F : RegulatedFaceFamily 4 nearFactor gap) (R : Box 4) (reach margin : ℕ)
    (hscale : ∀ i, (R i : ℕ) ≤ F.scale) (hreach : reach ≤ A * F.scale)
    (x : FreeBinaryShift 4) (anchor : Site 4) :
    (jointPalettePotentialRequests F R reach margin components vertices x anchor).card ≤
      volume R * incomingRunTransferLoadBound 4 A * (components + 1 + 8 * components * vertices ^ 2) := by
  have hc := actualRunCandidateCodes_card_le F R margin A hscale hreach x anchor
  unfold jointPalettePotentialRequests
  calc
    _ ≤ ∑ code ∈ actualRunCandidateCodes F R reach margin x anchor,
      ((Finset.univ : Finset (JointPaletteDecoration components vertices)).image (decoratedPaletteCode code)).card :=
        Finset.card_biUnion_le
    _ ≤ ∑ _code ∈ actualRunCandidateCodes F R reach margin x anchor,
      Fintype.card (JointPaletteDecoration components vertices) :=
        Finset.sum_le_sum (fun _ _ => Finset.card_image_le.trans (by simp))
    _ = (actualRunCandidateCodes F R reach margin x anchor).card *
      Fintype.card (JointPaletteDecoration components vertices) := by simp
    _ ≤ _ := by rw [jointPaletteDecoration_card]; exact Nat.mul_le_mul_right _ hc

theorem jointPalettePotentialRequests_canonical {nearFactor gap components vertices : ℕ}
    (F : RegulatedFaceFamily 4 nearFactor gap) (R : Box 4) (reach margin : ℕ)
    (x : FreeBinaryShift 4) (anchor : Site 4)
    (hne : (jointPalettePotentialRequests F R reach margin components vertices x anchor).Nonempty) :
    (F.boxAt x anchor).lower = anchor := by
  obtain ⟨code, hcode⟩ := hne
  obtain ⟨old, hold, _⟩ := Finset.mem_biUnion.mp hcode
  exact actualRunCandidateCodes_canonical F R margin x anchor ⟨old, hold⟩

theorem jointPalettePotentialRequests_isLocallyConstant {nearFactor gap reach components vertices : ℕ}
    (F : RegulatedFaceFamily 4 nearFactor gap) (R : Box 4) (margin : ℕ)
    (hexcl : ∀ x phase, MarkedPlaneExclusion (MacroGridFaceMarked (F.boxAt x) R phase reach margin))
    (hscale : ∀ i, (R i : ℕ) ≤ F.scale) (anchor : Site 4) :
    IsLocallyConstant (fun x => jointPalettePotentialRequests F R reach margin components vertices x anchor) :=
  (actualRunCandidateCodes_isLocallyConstant F R margin hscale hexcl anchor).comp
    (fun S : Finset ℕ => S.biUnion (fun code =>
      (Finset.univ : Finset (JointPaletteDecoration components vertices)).image (decoratedPaletteCode code)))

theorem jointPalettePotentialRequests_translate {nearFactor gap reach components vertices : ℕ}
    (F : RegulatedFaceFamily 4 nearFactor gap) (R : Box 4) (margin : ℕ)
    (hscale : ∀ i, (R i : ℕ) ≤ F.scale)
    (hexcl : ∀ x phase, MarkedPlaneExclusion (MacroGridFaceMarked (F.boxAt x) R phase reach margin))
    (g : Site 4) (x : FreeBinaryShift 4) (anchor : Site 4) :
    jointPalettePotentialRequests F R reach margin components vertices (shiftFree g x) (g + anchor) =
      jointPalettePotentialRequests F R reach margin components vertices x anchor := by
  unfold jointPalettePotentialRequests
  rw [actualRunCandidateCodes_translate F R margin hscale hexcl]

theorem chosenActiveRun_mem_jointPalettePotentialRequests
    {nearFactor gap reach components vertices : ℕ} {P : Finset (Box 4)} {R : Box 4}
    {M base h0 A window N : ℕ} (F : RegulatedFaceFamily 4 nearFactor gap) (margin : ℕ)
    (selected : WholeClassSelectorFamily P R M base h0 A window N)
    (x : FreeBinaryShift 4) (anchor : Site 4) {code : ℕ}
    (hcode : code ∈ chosenActiveRunRequests (reach := reach) F margin selected x anchor) :
    decoratedPaletteCode code (Sum.inr (Sum.inl ()) : JointPaletteDecoration components vertices) ∈
      jointPalettePotentialRequests F R reach margin components vertices x anchor :=
  mem_jointPalettePotentialRequests F R reach margin x anchor
    (chosenActiveRunRequests_subset F margin selected x anchor hcode) _

/-- Every real compact class and all of its potential signed corrections
enter the joint finite schedule at the actual compact lower-corner owner. -/
theorem WholeClassRunTuple.exists_joint_compact_requestCodes
    {nearFactor gap meshBound reach components vertices : ℕ}
    {P : Finset (Box 4)} {R : Box 4} {M base h0 A window N : ℕ}
    (data : WholeClassRunTuple P R M base h0 A window N)
    (F : RegulatedFaceFamily 4 nearFactor gap) (margin : ℕ)
    (hexcl : ∀ x phase, MarkedPlaneExclusion (MacroGridFaceMarked (F.boxAt x) R phase reach margin))
    (hmesh : ∀ j, (R j : ℕ) ≤ meshBound) (hreach : 2 * meshBound ≤ reach)
    (hscale : ∀ j, (R j : ℕ) ≤ F.scale)
    (x : FreeBinaryShift 4) (source : Site 4) (hcanonical : (F.boxAt x source).lower = source)
    (hreal : data.IsRealized F margin hexcl x source) :
    let anchor := (F.boxAt x (source + data.family.origin)).lower
    ∃ code ∈ actualRunCandidateCodes F R reach margin x anchor,
      (∀ component : Fin components,
        decoratedPaletteCode code (Sum.inl component : JointPaletteDecoration components vertices) ∈
          jointPalettePotentialRequests F R reach margin components vertices x anchor) ∧
      (∀ (component : Fin components) (axis : Fin 4) (endpoint : Bool)
        (fromIndex toIndex : Fin vertices),
        decoratedPaletteCode code (Sum.inr (Sum.inr (component, axis, endpoint, fromIndex, toIndex)) :
          JointPaletteDecoration components vertices) ∈
            jointPalettePotentialRequests F R reach margin components vertices x anchor) := by
  obtain ⟨phase, label, _, _, _, _, _, _, hc⟩ :=
    data.exists_actual_incoming_core_encoding F margin hexcl hmesh hreach hscale
      x source hcanonical hreal
  refine ⟨allPhaseIncomingRunCode F x R reach margin _ ⟨phase, label⟩, hc, ?_, ?_⟩
  · intro component
    exact mem_jointPalettePotentialRequests F R reach margin x _ hc _
  · intro component axis endpoint fromIndex toIndex
    exact mem_jointPalettePotentialRequests F R reach margin x _ hc _

theorem exists_continuous_joint_palette_coloring
    {nearFactor gap reach components vertices A : ℕ}
    (F : RegulatedFaceFamily 4 nearFactor gap) (R : Box 4) (margin : ℕ)
    (hscale : ∀ i, (R i : ℕ) ≤ F.scale) (hreach : reach ≤ A * F.scale)
    (hexcl : ∀ x phase, MarkedPlaneExclusion (MacroGridFaceMarked (F.boxAt x) R phase reach margin))
    (C L : ℕ) (hL : C + 1 ≤ L) :
    ∃ color : FreeBinaryShift 4 → Site 4 → ℕ → ℕ,
      (∀ p k, IsLocallyConstant (fun x => color x p k)) ∧
      (∀ g x p k, color (shiftFree g x) (g + p) k = color x p k) ∧
      (∀ x p k, k ∈ jointPalettePotentialRequests F R reach margin components vertices x p →
        color x p k < (2 * L)^4 * (actualCoarseChartBound 4 1 *
          (volume R * incomingRunTransferLoadBound 4 A * (components + 1 + 8 * components * vertices^2)))) ∧
      (∀ x p q k l,
        k ∈ jointPalettePotentialRequests F R reach margin components vertices x p →
        l ∈ jointPalettePotentialRequests F R reach margin components vertices x q →
        CoordinateDistLE (C * F.scale) p q → (p, k) ≠ (q, l) → color x p k ≠ color x q l) := by
  apply exists_continuous_actual_owner_slot_coloring F C L
    (volume R * incomingRunTransferLoadBound 4 A * (components + 1 + 8 * components * vertices^2)) hL
    (jointPalettePotentialRequests F R reach margin components vertices)
  · exact jointPalettePotentialRequests_isLocallyConstant F R margin hexcl hscale
  · intro g x p
    exact jointPalettePotentialRequests_translate F R margin hscale hexcl g x p
  · exact jointPalettePotentialRequests_canonical F R reach margin
  · exact jointPalettePotentialRequests_card_le F R reach margin hscale hreach

end ContinuousRectangleTilings
