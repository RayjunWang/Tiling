import Theorems.RectangleTilingsSelectedCompleteEdgeCurrent

/-!
# Actual source support of compact cores and literal run transfers

A real owner receiving any core or route endpoint forces the actual macro
source into its five-scale incoming chart. Thus additional selected
classes outside that chart have zero literal owner vector; their packet
replacements may be retained whole without changing the current.
-/

set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section

namespace ContinuousRectangleTilings

open scoped BigOperators Classical

theorem VariableRunTemplate.core_subset {d M base h0 : ℕ} {C : AlignedAnchorClass d}
    (T : VariableRunTemplate C M base h0) :
    (runGeometryBox C.origin T.core).cells ⊆ C.assembledBox.cells := by
  rw [T.assembled_box]
  intro z hz i
  have hzi := hz i
  change C.origin i ≤ z i ∧ z i < C.origin i + (T.core i : ℤ) at hzi
  change C.origin i ≤ z i ∧ z i < C.origin i + ((T.core i + M * T.tails i : ℕ) : ℤ)
  push_cast
  exact ⟨hzi.1, hzi.2.trans_le (by have h : (0 : ℤ) ≤ (M * T.tails i : ℕ) := Nat.cast_nonneg _; push_cast at h; omega)⟩

section

variable {nearFactor gap meshBound reach : ℕ} {P : Finset (Box 4)} {R : Box 4}
    {M base h0 A window N : ℕ}
    (data : WholeClassRunTuple P R M base h0 A window N)
    (F : RegulatedFaceFamily 4 nearFactor gap) (margin : ℕ)
    (hexcl : ∀ x phase, MarkedPlaneExclusion (MacroGridFaceMarked (F.boxAt x) R phase reach margin))
    (x : FreeBinaryShift 4) (source : Site 4) (hreal : data.IsRealized F margin hexcl x source)

include hreal

theorem WholeClassRunTuple.core_owner_incoming_chart
    (hscale : ∀ j, (R j : ℕ) ≤ F.scale) {H : HalfOpenLatticeBox 4}
    (hH : H ∈ actualCarrierSlots F x (runGeometryCells
      (runGeometryBox (source + data.family.origin) data.template.core))) :
    F.boxAt x source ∈ nearbyAssignedBoxes F x 5 H.lower := by
  obtain ⟨phase, label, _, _, hfamily⟩ := hreal.1
  obtain ⟨template, hcore, _, _⟩ := data.template.exists_of_eq_translate hfamily
  have horigin := congrArg AlignedAnchorClass.origin hfamily
  obtain ⟨z, hz, hzH⟩ := Finset.mem_image.mp hH
  have hzcore : z ∈ (runGeometryBox
      (localCatalogueFamily F x R phase reach margin (hexcl x phase) source label).family.origin template.core).cells := by
    rw [horigin, hcore]
    exact (mem_runGeometryCells _ _).mp hz
  have hslot : H ∈ actualCarrierSlots F x (runGeometryCells
      (localCatalogueFamily F x R phase reach margin (hexcl x phase) source label).family.assembledBox) :=
    Finset.mem_image.mpr ⟨z, (mem_runGeometryCells _ _).mpr (template.core_subset hzcore), hzH⟩
  exact actual_class_owner_incoming_chart F x R phase margin (hexcl x phase) source label hscale hslot

theorem WholeClassRunTuple.core_vector_eq_zero_of_source_outside_chart
    (hscale : ∀ j, (R j : ℕ) ≤ F.scale) (reference : Site 4)
    (href : (F.boxAt x reference).lower = reference)
    (hout : F.boxAt x source ∉ nearbyAssignedBoxes F x 5 reference) :
    actualCarrierVector F x P (runGeometryCells
      (runGeometryBox (source + data.family.origin) data.template.core)) (F.boxAt x reference) = 0 := by
  apply actualCarrierVector_eq_zero_outside
  intro hH
  have h := data.core_owner_incoming_chart F margin hexcl x source hreal hscale hH
  rw [href] at h
  exact hout h

theorem WholeClassRunTuple.route_owner_incoming_chart
    (hmesh : ∀ j, (R j : ℕ) ≤ meshBound) (hreach : 2 * meshBound ≤ reach)
    (hscale : ∀ j, (R j : ℕ) ≤ F.scale)
    (i : Fin 4) (hi : data.template.tails i ≠ 0) (v : Fin (data.route i hi).count) :
    F.boxAt x source ∈ nearbyAssignedBoxes F x 5 (((data.route i hi).owner v).translate source).lower := by
  obtain ⟨phase, label, _, _, hfamily⟩ := hreal.1
  exact actual_class_owner_incoming_chart F x R phase margin (hexcl x phase) source label hscale
    (data.owner_mem_actual_class_slots F margin hexcl hmesh hreach x source hreal phase label hfamily i hi v)

theorem WholeClassRunTuple.edge_vector_eq_zero_of_source_outside_chart
    (hmesh : ∀ j, (R j : ℕ) ≤ meshBound) (hreach : 2 * meshBound ≤ reach)
    (hscale : ∀ j, (R j : ℕ) ≤ F.scale)
    (hM : ∀ C ∈ P, ∀ j : Fin 4, (C j : ℕ) ∣ M) (negative : Bool)
    (e : ChosenDirectedRunEdge data) (reference : Site 4)
    (href : (F.boxAt x reference).lower = reference)
    (hout : F.boxAt x source ∉ nearbyAssignedBoxes F x 5 reference) :
    data.physicalEdgeVector hM negative source e (F.boxAt x reference) = 0 := by
  have howner (v : Fin (data.route e.axis e.active).count) :
      F.boxAt x reference ≠ ((data.route e.axis e.active).owner v).translate source := by
    intro he
    have h := data.route_owner_incoming_chart F margin hexcl x source hreal hmesh hreach hscale e.axis e.active v
    rw [← he, href] at h
    exact hout h
  simp only [WholeClassRunTuple.physicalEdgeVector, faceOwnerCharge,
    if_neg (howner e.toIndex), if_neg (howner e.fromIndex), add_zero]

end

end ContinuousRectangleTilings
