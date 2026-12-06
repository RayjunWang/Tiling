import Theorems.RectangleTilingsChosenRunVector

/-!
# Selected real route edges belong to the actual candidate schedule

Every selected route owner is an actual slot of its realized class.
The real macro source lies in the proved incoming chart of each slot.
This constructs the literal source/class/axis/two-owner incoming label.
-/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

open scoped BigOperators Topology Classical

theorem assignedBox_lower_reference {d nearFactor gap : ℕ}
    (F : RegulatedFaceFamily d nearFactor gap) (x : FreeBinaryShift d)
    {D : HalfOpenLatticeBox d} (hD : ∃ w, F.boxAt x w = D) : F.boxAt x D.lower = D := by
  obtain ⟨w, rfl⟩ := hD
  have hlow : (F.boxAt x w).lower ∈ (F.boxAt x w).cells := by
    intro j
    have h := (F.boxAt_width x w j).1
    exact ⟨le_rfl, by have hg : (0 : ℤ) ≤ gap := Nat.cast_nonneg _; omega⟩
  exact F.boxAt_agrees_on_box x hlow

theorem actual_class_owner_incoming_chart {d nearFactor gap reach : ℕ}
    (F : RegulatedFaceFamily d nearFactor gap) (x : FreeBinaryShift d) (R : Box d) (phase : Offset R) (margin : ℕ)
    (hx : MarkedPlaneExclusion (MacroGridFaceMarked (F.boxAt x) R phase reach margin))
    (source : Site d) (label : ActualOwnerJointLabel F x R phase reach margin source)
    (hscale : ∀ j, (R j : ℕ) ≤ F.scale) {D : HalfOpenLatticeBox d}
    (hD : D ∈ actualCarrierSlots F x
      (runGeometryCells (localCatalogueFamily F x R phase reach margin hx source label).family.assembledBox)) :
    F.boxAt x source ∈ nearbyAssignedBoxes F x 5 D.lower := by
  let T := localCatalogueFamily F x R phase reach margin hx source label
  obtain ⟨z, hz, hzD⟩ := Finset.mem_image.mp hD
  have href : F.boxAt x D.lower = D := assignedBox_lower_reference F x ⟨z, hzD⟩
  have hzTarget : z ∈ (F.boxAt x D.lower).cells := by
    rw [href, ← hzD]
    exact F.boxAt_contains x z
  rw [← T.family.cells_partition] at hz
  obtain ⟨t, _, ht⟩ := Finset.mem_biUnion.mp hz
  exact catalogue_source_owner_mem_incoming_chart F x R phase reach margin source D.lower
    (localWitnessBoxes F x R phase reach source) hx hscale label t ((mem_runGeometryCells _ _).mp ht) hzTarget

theorem WholeClassRunTuple.owner_mem_actual_class_slots
    {nearFactor gap meshBound reach : ℕ} {P : Finset (Box 4)} {R : Box 4} {M base h0 A window N : ℕ}
    (data : WholeClassRunTuple P R M base h0 A window N) (F : RegulatedFaceFamily 4 nearFactor gap) (margin : ℕ)
    (hexcl : ∀ x phase, MarkedPlaneExclusion (MacroGridFaceMarked (F.boxAt x) R phase reach margin))
    (hmesh : ∀ j, (R j : ℕ) ≤ meshBound) (hreach : 2*meshBound ≤ reach)
    (x : FreeBinaryShift 4) (source : Site 4) (hreal : data.IsRealized F margin hexcl x source)
    (phase : Offset R) (label : ActualOwnerJointLabel F x R phase reach margin source)
    (hfamily : (localCatalogueFamily F x R phase reach margin (hexcl x phase) source label).family = data.family.translate source)
    (i : Fin 4) (hi : data.template.tails i ≠ 0) (D : Fin (data.route i hi).count) :
    ((data.route i hi).owner D).translate source ∈ actualCarrierSlots F x
      (runGeometryCells (localCatalogueFamily F x R phase reach margin (hexcl x phase) source label).family.assembledBox) := by
  obtain ⟨template, _, _, hrod⟩ := data.template.exists_of_eq_translate hfamily
  have howner : ((data.route i hi).owner D).translate source ∈
      actualCarrierSlots F x (runGeometryCells ((data.route i hi).region.translate source)) := by
    rw [data.full_actual_owner_cover F margin hexcl hmesh hreach x source hreal i hi]
    exact Finset.mem_image.mpr ⟨D, Finset.mem_univ _, rfl⟩
  obtain ⟨z, hz, hzOwner⟩ := Finset.mem_image.mp howner
  have hzRod : z ∈ (template.rod i).cells := by
    rw [hrod i, ← data.rod_eq i hi]
    exact (mem_runGeometryCells _ _).mp hz
  exact Finset.mem_image.mpr ⟨z, (mem_runGeometryCells _ _).mpr (template.rod_subset i hzRod), hzOwner⟩

/-- At a canonical macro source, every selected route edge has a genuine
incoming label at any of its real owner anchors, in particular the
oriented negative owner of its positive packet. -/
theorem WholeClassRunTuple.exists_actual_incoming_edge_label
    {nearFactor gap meshBound reach : ℕ} {P : Finset (Box 4)} {R : Box 4} {M base h0 A window N : ℕ}
    (data : WholeClassRunTuple P R M base h0 A window N) (F : RegulatedFaceFamily 4 nearFactor gap) (margin : ℕ)
    (hexcl : ∀ x phase, MarkedPlaneExclusion (MacroGridFaceMarked (F.boxAt x) R phase reach margin))
    (hmesh : ∀ j, (R j : ℕ) ≤ meshBound) (hreach : 2*meshBound ≤ reach)
    (hscale : ∀ j, (R j : ℕ) ≤ F.scale)
    (x : FreeBinaryShift 4) (source : Site 4) (hcanonical : (F.boxAt x source).lower = source)
    (hreal : data.IsRealized F margin hexcl x source)
    (i : Fin 4) (hi : data.template.tails i ≠ 0) (D E target : Fin (data.route i hi).count) :
    ∃ phase : Offset R,
    ∃ label : IncomingRunTransferLabel F x R phase reach margin (((data.route i hi).owner target).translate source).lower,
      relativeRunPhase R phase source = data.phase ∧
      label.1.1.val = F.boxAt x source ∧ jointLabelRankCode label.1.2.1.val = data.rank ∧
      label.1.2.2.1.val = ((data.route i hi).owner D).translate source ∧ label.1.2.2.2 = i.succ ∧
      label.2.val = ((data.route i hi).owner E).translate source := by
  obtain ⟨phase, joint, hphase, hrank, hfamily⟩ := hreal.1
  have hslot (v : Fin (data.route i hi).count) := data.owner_mem_actual_class_slots F margin hexcl hmesh hreach
    x source hreal phase joint hfamily i hi v
  have hchart (v : Fin (data.route i hi).count) : ((data.route i hi).owner v).translate source ∈
      localWitnessBoxes F x R phase reach source :=
    localCatalogueFamily_slots_subset F x R phase reach margin (hexcl x phase) source joint hmesh hreach (hslot v)
  have hsource := actual_class_owner_incoming_chart F x R phase margin (hexcl x phase) source joint hscale (hslot target)
  let sourceBox : HalfOpenLatticeBox 4 := ⟨source, (F.boxAt x source).upper⟩
  have hsourceBox : sourceBox = F.boxAt x source := by
    apply HalfOpenLatticeBox.ext
    · exact hcanonical.symm
    · rfl
  have hsourceMem : sourceBox ∈ nearbyAssignedBoxes F x 5 (((data.route i hi).owner target).translate source).lower := by
    rw [hsourceBox]
    exact hsource
  let label : IncomingRunTransferLabel F x R phase reach margin (((data.route i hi).owner target).translate source).lower :=
    ⟨⟨⟨sourceBox, hsourceMem⟩, joint, ⟨_, hchart D⟩, i.succ⟩, ⟨_, hchart E⟩⟩
  exact ⟨phase, label, hphase, hsourceBox, hrank, rfl, rfl, rfl⟩

theorem WholeClassRunTuple.exists_actual_incoming_edge_encoding
    {nearFactor gap meshBound reach : ℕ} {P : Finset (Box 4)} {R : Box 4} {M base h0 A window N : ℕ}
    (data : WholeClassRunTuple P R M base h0 A window N) (F : RegulatedFaceFamily 4 nearFactor gap) (margin : ℕ)
    (hexcl : ∀ x phase, MarkedPlaneExclusion (MacroGridFaceMarked (F.boxAt x) R phase reach margin))
    (hmesh : ∀ j, (R j : ℕ) ≤ meshBound) (hreach : 2*meshBound ≤ reach) (hscale : ∀ j, (R j : ℕ) ≤ F.scale)
    (x : FreeBinaryShift 4) (source : Site 4) (hcanonical : (F.boxAt x source).lower=source)
    (hreal : data.IsRealized F margin hexcl x source)
    (i : Fin 4) (hi : data.template.tails i ≠ 0) (target : Fin (data.route i hi).count) :
    ∃ phase : Offset R,
    ∃ encode : (Fin (data.route i hi).count × Fin (data.route i hi).count) ↪
        IncomingRunTransferLabel F x R phase reach margin (((data.route i hi).owner target).translate source).lower,
      relativeRunPhase R phase source=data.phase ∧ ∀ e,
      (encode e).1.1.val=F.boxAt x source ∧ jointLabelRankCode (encode e).1.2.1.val=data.rank ∧
      (encode e).1.2.2.1.val=((data.route i hi).owner e.1).translate source ∧ (encode e).1.2.2.2=i.succ ∧
      (encode e).2.val=((data.route i hi).owner e.2).translate source ∧
      allPhaseIncomingRunCode F x R reach margin (((data.route i hi).owner target).translate source).lower
        ⟨phase, encode e⟩ ∈ actualRunCandidateCodes F R reach margin x (((data.route i hi).owner target).translate source).lower := by
  obtain ⟨phase, joint, hphase, hrank, hfamily⟩ := hreal.1
  have hslot (v : Fin (data.route i hi).count) := data.owner_mem_actual_class_slots F margin hexcl hmesh hreach
    x source hreal phase joint hfamily i hi v
  have hchart (v : Fin (data.route i hi).count) : ((data.route i hi).owner v).translate source ∈
      localWitnessBoxes F x R phase reach source :=
    localCatalogueFamily_slots_subset F x R phase reach margin (hexcl x phase) source joint hmesh hreach (hslot v)
  have hsource := actual_class_owner_incoming_chart F x R phase margin (hexcl x phase) source joint hscale (hslot target)
  let sourceBox : HalfOpenLatticeBox 4 := ⟨source, (F.boxAt x source).upper⟩
  have hsourceBox : sourceBox=F.boxAt x source := HalfOpenLatticeBox.ext hcanonical.symm rfl
  have hsourceMem : sourceBox ∈ nearbyAssignedBoxes F x 5 (((data.route i hi).owner target).translate source).lower := by
    rw [hsourceBox]
    exact hsource
  let encode : (Fin (data.route i hi).count × Fin (data.route i hi).count) ↪
      IncomingRunTransferLabel F x R phase reach margin (((data.route i hi).owner target).translate source).lower := {
    toFun := fun e => ⟨⟨⟨sourceBox, hsourceMem⟩, joint, ⟨_, hchart e.1⟩, i.succ⟩, ⟨_, hchart e.2⟩⟩
    inj' := by
      intro a b he
      apply Prod.ext
      · apply (data.route i hi).owner_injective
        apply HalfOpenLatticeBox.translate_injective source
        exact congrArg (fun label => label.1.2.2.1.val) he
      · apply (data.route i hi).owner_injective
        apply HalfOpenLatticeBox.translate_injective source
        exact congrArg (fun label => label.2.val) he }
  obtain ⟨z, _, hz⟩ := Finset.mem_image.mp (hslot target)
  have href := assignedBox_lower_reference F x ⟨z, hz⟩
  have htarget : (F.boxAt x (((data.route i hi).owner target).translate source).lower).lower =
      (((data.route i hi).owner target).translate source).lower := by rw [href]
  refine ⟨phase, encode, hphase, ?_⟩
  intro e
  refine ⟨hsourceBox, hrank, rfl, rfl, rfl, ?_⟩
  unfold actualRunCandidateCodes
  rw [if_pos htarget]
  exact Finset.mem_image.mpr ⟨⟨phase, encode e⟩, by simp, rfl⟩

theorem WholeClassRunTuple.exists_actual_candidate_code_embedding
    {nearFactor gap meshBound reach : ℕ} {P : Finset (Box 4)} {R : Box 4} {M base h0 A window N : ℕ}
    (data : WholeClassRunTuple P R M base h0 A window N) (F : RegulatedFaceFamily 4 nearFactor gap) (margin : ℕ)
    (hexcl : ∀ x phase, MarkedPlaneExclusion (MacroGridFaceMarked (F.boxAt x) R phase reach margin))
    (hmesh : ∀ j, (R j : ℕ) ≤ meshBound) (hreach : 2*meshBound ≤ reach) (hscale : ∀ j, (R j : ℕ) ≤ F.scale)
    (x : FreeBinaryShift 4) (source : Site 4) (hcanonical : (F.boxAt x source).lower=source)
    (hreal : data.IsRealized F margin hexcl x source)
    (i : Fin 4) (hi : data.template.tails i ≠ 0) (target : Fin (data.route i hi).count) :
    ∃ encode : (Fin (data.route i hi).count × Fin (data.route i hi).count) ↪ ℕ,
      ∀ e, encode e ∈ actualRunCandidateCodes F R reach margin x (((data.route i hi).owner target).translate source).lower := by
  obtain ⟨phase, code, _, hcode⟩ := data.exists_actual_incoming_edge_encoding F margin hexcl hmesh hreach hscale
    x source hcanonical hreal i hi target
  let anchor := (((data.route i hi).owner target).translate source).lower
  refine ⟨{
    toFun := fun e => allPhaseIncomingRunCode F x R reach margin anchor ⟨phase, code e⟩
    inj' := ?_ }, ?_⟩
  · intro a b he
    apply code.injective
    apply incomingRunRelativeDescriptor_injective F x R phase reach margin anchor
    have hd : allPhaseIncomingRunDescriptor F x R reach margin anchor ⟨phase, code a⟩ =
        allPhaseIncomingRunDescriptor F x R reach margin anchor ⟨phase, code b⟩ := Encodable.encode_injective he
    exact congrArg Prod.snd hd
  · intro e
    exact (hcode e).2.2.2.2.2

end ContinuousRectangleTilings
