import Theorems.RectangleTilingsRelativeClassRunTuples

/-!
# Actual catalogue routes produce realized normalized class/run tuples

The owner enumeration is a bijection with the literal bottom-slice owner
set. The count is the proved actual coarse-chart bound, and the complete
run stays in the proved five-scale source window.
-/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

open scoped BigOperators Topology Classical

theorem exists_relative_class_run_tuple_of_actual_route
    {nearFactor gap meshBound reach M base h0 A window : ℕ}
    (F : RegulatedFaceFamily 4 nearFactor gap) (x : FreeBinaryShift 4) (P : Finset (Box 4))
    (R : Box 4) (phase : Offset R) (margin : ℕ)
    (hexcl : ∀ x phase, MarkedPlaneExclusion (MacroGridFaceMarked (F.boxAt x) R phase reach margin))
    (source : Site 4) (label : ActualOwnerJointLabel F x R phase reach margin source)
    (template : VariableRunTemplate (localCatalogueFamily F x R phase reach margin (hexcl x phase) source label).family M base h0)
    (i : Fin 4) (hi : template.tails i ≠ 0) (h0pos : 0 < h0) (hMpos : 0 < M)
    (hmesh : ∀ j, (R j : ℕ) ≤ meshBound) (hreach : 2*meshBound ≤ reach)
    (hscale : ∀ j, (R j : ℕ) ≤ F.scale) (hreachScale : reach ≤ A*F.scale) (hwindow : 5*F.scale ≤ window)
    (hP : TwoAxisCondition P) (hM : ∀ C ∈ P, ∀ j : Fin 4, (C j : ℕ) ∣ M)
    (routing : CommonIntervalOwnerRouting F x P (template.rod i) i
      (fun D : CommonIntervalSlot F x (template.rod i) i => D.val))
    (hweights : ∀ D E, routing.weight D E ∈ actualRunWeightCatalogue P i M (actualCoarseChartBound 4 (4+A))) :
    ∃ data : RelativeClassRunTuple P R i M base h0 A window (actualCoarseChartBound 4 (4+A)),
      data.IsRealized F margin hexcl x source ∧ data.phase = relativeRunPhase R phase source ∧
      data.rank = jointLabelRankCode label.val ∧
      data.family = (localCatalogueFamily F x R phase reach margin (hexcl x phase) source label).family.translate (-source) ∧
      data.template.core = template.core ∧ data.template.tails = template.tails := by
  let B := template.rod i
  let U := runGeometryCells (literalSliceBox B i (B.lower i))
  obtain ⟨e, hinjective, hcover⟩ := actual_owner_fin_enumeration F x U
  have hcount : (actualCarrierSlots F x U).card ≤ actualCoarseChartBound 4 (4+A) := by
    simpa only [CommonIntervalSlot, Fintype.card_coe] using
      actual_run_slice_slot_card_le F x R phase reach margin (hexcl x phase) source label hmesh hreach template hMpos
        i hi A hscale hreachScale
  obtain ⟨z, hz⟩ := template.rod_nonempty h0pos hMpos i hi
  have hpositive (j : Fin 4) : B.lower j < B.upper j := lt_of_le_of_lt (hz j).1 (hz j).2
  have hbound : ∀ u ∈ runGeometryCells B, CoordinateDistLE window u source := by
    intro u hu
    exact (localCatalogueFamily_assembled_sites_near F x R phase margin (hexcl x phase) source label hscale
      (template.rod_subset i ((mem_runGeometryCells _ _).mp hu))).mono hwindow
  let routingFin := routing.reindex e
  have hweightsFin : ∀ D E, routingFin.weight D E ∈ actualRunWeightCatalogue P i M (actualCoarseChartBound 4 (4+A)) :=
    fun D E => hweights (e D) (e E)
  let normalized : RelativeRunRouting P i M A window (actualCoarseChartBound 4 (4+A)) :=
    routingFin.normalize hP hMpos hM hcount hpositive hinjective hweightsFin source hbound
  have hreal : normalized.IsRealized F x source :=
    routingFin.normalize_isRealized hP hMpos hM hcount hpositive hinjective hweightsFin source hbound hcover.symm
  let data : RelativeClassRunTuple P R i M base h0 A window (actualCoarseChartBound 4 (4+A)) := {
    phase := relativeRunPhase R phase source
    rank := jointLabelRankCode label.val
    family := (localCatalogueFamily F x R phase reach margin (hexcl x phase) source label).family.translate (-source)
    template := template.translate (-source)
    active := hi
    route := normalized
    rod_eq := (template.translate_rod (-source) i).symm }
  refine ⟨data, ⟨?_, hreal⟩, rfl, rfl, rfl, rfl, rfl⟩
  refine ⟨phase, label, rfl, rfl, ?_⟩
  change (localCatalogueFamily F x R phase reach margin (hexcl x phase) source label).family =
    ((localCatalogueFamily F x R phase reach margin (hexcl x phase) source label).family.translate (-source)).translate source
  rw [AlignedAnchorClass.translate_add, add_neg_cancel, AlignedAnchorClass.translate_zero]

/-- The witness comes from the existing real finite-graph route theorem,
with the original template and all physical interval data retained. -/
theorem exists_actual_relative_class_run_tuple
    {nearFactor gap meshBound reach M base h0 A window : ℕ}
    (F : RegulatedFaceFamily 4 nearFactor gap) (x : FreeBinaryShift 4) (P : Finset (Box 4))
    (R : Box 4) (phase : Offset R) (margin : ℕ)
    (hexcl : ∀ x phase, MarkedPlaneExclusion (MacroGridFaceMarked (F.boxAt x) R phase reach margin))
    (source : Site 4) (label : ActualOwnerJointLabel F x R phase reach margin source)
    (template : VariableRunTemplate (localCatalogueFamily F x R phase reach margin (hexcl x phase) source label).family M base h0)
    (i : Fin 4) (hi : template.tails i ≠ 0) (h0pos : 0 < h0) (hMpos : 0 < M)
    (hmesh : ∀ j, (R j : ℕ) ≤ meshBound) (hreach : 2*meshBound ≤ reach)
    (hscale : ∀ j, (R j : ℕ) ≤ F.scale) (hreachScale : reach ≤ A*F.scale) (hwindow : 5*F.scale ≤ window)
    (hP : TwoAxisCondition P) (original : ↥P)
    (hAR : ∀ j, (original.val j : ℤ) ∣ (R j : ℤ)) (hM : ∀ C ∈ P, ∀ j : Fin 4, (C j : ℕ) ∣ M) :
    ∃ data : RelativeClassRunTuple P R i M base h0 A window (actualCoarseChartBound 4 (4+A)),
      data.IsRealized F margin hexcl x source ∧ data.phase = relativeRunPhase R phase source ∧
      data.rank = jointLabelRankCode label.val ∧
      data.family = (localCatalogueFamily F x R phase reach margin (hexcl x phase) source label).family.translate (-source) ∧
      data.template.core = template.core ∧ data.template.tails = template.tails := by
  obtain ⟨routing, hweights⟩ := exists_actual_run_routing_in_fixed_catalogue F x R phase reach margin (hexcl x phase)
    source label hmesh hreach template h0pos hMpos i hi A hscale hreachScale hP original hAR hM
  exact exists_relative_class_run_tuple_of_actual_route F x P R phase margin hexcl source label template i hi h0pos hMpos
    hmesh hreach hscale hreachScale hwindow hP hM routing hweights

end ContinuousRectangleTilings
