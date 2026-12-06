import Theorems.RectangleTilingsActualClassRunTupleWitnesses

/-!
# Select one actual template together with all its active-axis routes

Keeping the template shared is essential for the compact-plus-four-rods
identity. Each active axis has a complete real route, while the phase,
joint class and template are selected only once for the whole class.
-/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

open scoped BigOperators Topology Classical

structure WholeClassRunTuple (P : Finset (Box 4)) (R : Box 4) (M base h0 A window N : ℕ) where
  phase : Offset R
  rank : (Fin 4 → ℕ) × (Fin 4 → ℕ)
  family : AlignedAnchorClass 4
  template : VariableRunTemplate family M base h0
  route : ∀ i : Fin 4, template.tails i ≠ 0 → RelativeRunRouting P i M A window N
  rod_eq : ∀ i hi, (route i hi).region = template.rod i

def WholeClassRunTuple.ClassRealized {nearFactor gap reach : ℕ} {P : Finset (Box 4)} {R : Box 4}
    {M base h0 A window N : ℕ} (data : WholeClassRunTuple P R M base h0 A window N)
    (F : RegulatedFaceFamily 4 nearFactor gap) (margin : ℕ)
    (hexcl : ∀ x phase, MarkedPlaneExclusion (MacroGridFaceMarked (F.boxAt x) R phase reach margin))
    (x : FreeBinaryShift 4) (anchor : Site 4) : Prop :=
  ∃ phase : Offset R, ∃ label : ActualOwnerJointLabel F x R phase reach margin anchor,
    relativeRunPhase R phase anchor = data.phase ∧ jointLabelRankCode label.val = data.rank ∧
      (localCatalogueFamily F x R phase reach margin (hexcl x phase) anchor label).family = data.family.translate anchor

def WholeClassRunTuple.IsRealized {nearFactor gap reach : ℕ} {P : Finset (Box 4)} {R : Box 4}
    {M base h0 A window N : ℕ} (data : WholeClassRunTuple P R M base h0 A window N)
    (F : RegulatedFaceFamily 4 nearFactor gap) (margin : ℕ)
    (hexcl : ∀ x phase, MarkedPlaneExclusion (MacroGridFaceMarked (F.boxAt x) R phase reach margin))
    (x : FreeBinaryShift 4) (anchor : Site 4) : Prop :=
  data.ClassRealized F margin hexcl x anchor ∧ ∀ i hi, (data.route i hi).IsRealized F x anchor

theorem WholeClassRunTuple.classRealized_congr {nearFactor gap reach : ℕ} {P : Finset (Box 4)} {R : Box 4}
    {M base h0 A window N : ℕ} (data : WholeClassRunTuple P R M base h0 A window N)
    (F : RegulatedFaceFamily 4 nearFactor gap) (margin : ℕ)
    (hexcl : ∀ x phase, MarkedPlaneExclusion (MacroGridFaceMarked (F.boxAt x) R phase reach margin))
    (hmesh : ∀ j, (R j : ℕ) ≤ F.scale) (hwindow : reach+4*F.scale ≤ window)
    {x y : FreeBinaryShift 4} {p q : Site 4}
    (he : normalizedCoarseChartCode F window x p = normalizedCoarseChartCode F window y q) :
    data.ClassRealized F margin hexcl x p ↔ data.ClassRealized F margin hexcl y q := by
  have transport {x y : FreeBinaryShift 4} {p q : Site 4}
      (he : normalizedCoarseChartCode F window x p = normalizedCoarseChartCode F window y q)
      (hc : data.ClassRealized F margin hexcl x p) : data.ClassRealized F margin hexcl y q := by
    obtain ⟨phase, label, hphase, hrank, hfamily⟩ := hc
    obtain ⟨label', hlabel⟩ := exists_actualOwnerJointLabel_transport F he R phase margin p hmesh
      (CoordinateDistLE.refl 0 p) (by omega) (hexcl x phase) (hexcl y _) label
    have hf := localCatalogueFamily_transport F he R phase margin p hmesh (CoordinateDistLE.refl 0 p)
      (by omega) (hexcl x phase) (hexcl y _) label label' hlabel
    rw [hfamily, AlignedAnchorClass.translate_add] at hf
    have hnew : data.ClassRealized F margin hexcl y (q-p+p) :=
      ⟨translateRunPhase R (q-p) phase, label', (relativeRunPhase_translate R (q-p) p phase).trans hphase,
        hlabel.trans hrank, hf⟩
    simpa only [sub_add_cancel] using hnew
  exact ⟨transport he, transport he.symm⟩

theorem WholeClassRunTuple.isRealized_congr {nearFactor gap reach : ℕ} {P : Finset (Box 4)} {R : Box 4}
    {M base h0 A window N : ℕ} (data : WholeClassRunTuple P R M base h0 A window N)
    (F : RegulatedFaceFamily 4 nearFactor gap) (margin : ℕ)
    (hexcl : ∀ x phase, MarkedPlaneExclusion (MacroGridFaceMarked (F.boxAt x) R phase reach margin))
    (hmesh : ∀ j, (R j : ℕ) ≤ F.scale) (hwindow : reach+4*F.scale ≤ window)
    {x y : FreeBinaryShift 4} {p q : Site 4}
    (he : normalizedCoarseChartCode F window x p = normalizedCoarseChartCode F window y q) :
    data.IsRealized F margin hexcl x p ↔ data.IsRealized F margin hexcl y q := by
  apply and_congr (data.classRealized_congr F margin hexcl hmesh hwindow he)
  exact forall_congr' (fun i => forall_congr' (fun hi => (data.route i hi).isRealized_congr F he))

theorem exists_actual_whole_class_run_tuple
    {nearFactor gap meshBound reach M base h0 A window : ℕ}
    (F : RegulatedFaceFamily 4 nearFactor gap) (x : FreeBinaryShift 4) (P : Finset (Box 4))
    (R : Box 4) (phase : Offset R) (margin : ℕ)
    (hexcl : ∀ x phase, MarkedPlaneExclusion (MacroGridFaceMarked (F.boxAt x) R phase reach margin))
    (source : Site 4) (label : ActualOwnerJointLabel F x R phase reach margin source)
    (template : VariableRunTemplate (localCatalogueFamily F x R phase reach margin (hexcl x phase) source label).family M base h0)
    (h0pos : 0 < h0) (hMpos : 0 < M)
    (hmesh : ∀ j, (R j : ℕ) ≤ meshBound) (hreach : 2*meshBound ≤ reach)
    (hscale : ∀ j, (R j : ℕ) ≤ F.scale) (hreachScale : reach ≤ A*F.scale) (hwindow : 5*F.scale ≤ window)
    (hP : TwoAxisCondition P) (original : ↥P)
    (hAR : ∀ j, (original.val j : ℤ) ∣ (R j : ℤ)) (hM : ∀ C ∈ P, ∀ j : Fin 4, (C j : ℕ) ∣ M) :
    ∃ data : WholeClassRunTuple P R M base h0 A window (actualCoarseChartBound 4 (4+A)),
      data.IsRealized F margin hexcl x source ∧ data.phase = relativeRunPhase R phase source ∧
      data.rank = jointLabelRankCode label.val ∧ data.template.core = template.core ∧ data.template.tails = template.tails := by
  let family := (localCatalogueFamily F x R phase reach margin (hexcl x phase) source label).family.translate (-source)
  let normalizedTemplate := template.translate (-source)
  have haxis (i : Fin 4) (_hi : normalizedTemplate.tails i ≠ 0) :
      ∃ route : RelativeRunRouting P i M A window (actualCoarseChartBound 4 (4+A)),
        route.IsRealized F x source ∧ route.region = normalizedTemplate.rod i := by
    obtain ⟨d, hd, _, _, hfamily, hcore, htail⟩ := exists_actual_relative_class_run_tuple F x P R phase margin hexcl
      source label template i _hi h0pos hMpos hmesh hreach hscale hreachScale hwindow hP original hAR hM
    refine ⟨d.route, hd.2, ?_⟩
    rw [d.rod_eq]
    simp only [VariableRunTemplate.rod]
    rw [hcore, htail, hfamily]
    rfl
  choose route hreal hrod using haxis
  let data : WholeClassRunTuple P R M base h0 A window (actualCoarseChartBound 4 (4+A)) := {
    phase := relativeRunPhase R phase source
    rank := jointLabelRankCode label.val
    family := family
    template := normalizedTemplate
    route := route
    rod_eq := hrod }
  refine ⟨data, ⟨?_, hreal⟩, rfl, rfl, rfl, rfl⟩
  refine ⟨phase, label, rfl, rfl, ?_⟩
  change (localCatalogueFamily F x R phase reach margin (hexcl x phase) source label).family =
    ((localCatalogueFamily F x R phase reach margin (hexcl x phase) source label).family.translate (-source)).translate source
  rw [AlignedAnchorClass.translate_add, add_neg_cancel, AlignedAnchorClass.translate_zero]

end ContinuousRectangleTilings
