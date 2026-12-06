import Theorems.RectangleTilingsNormalizeRunRouting

/-!
# Actual phase, joint class, run template and routing in one relative tuple

The realization predicate identifies an actual phase and joint class,
its complete aligned family, the literal template rod and a whole actual
route with complete owner support. Its congruence is derived from the
checked finite chart and family transport theorems.
-/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

open scoped BigOperators Topology Classical

theorem AlignedAnchorClass.translate_add {d : ℕ} (C : AlignedAnchorClass d) (g h : Site d) :
    (C.translate g).translate h = C.translate (h+g) := by
  apply AlignedAnchorClass.eq_of_fields
  · change h+(g+C.origin) = (h+g)+C.origin
    abel
  · rfl
  · rfl
  · rfl

theorem AlignedAnchorClass.translate_zero {d : ℕ} (C : AlignedAnchorClass d) : C.translate 0 = C := by
  apply AlignedAnchorClass.eq_of_fields
  · exact zero_add _
  · rfl
  · rfl
  · rfl

structure RelativeClassRunTuple (P : Finset (Box 4)) (R : Box 4) (i : Fin 4) (M base h0 A window N : ℕ) where
  phase : Offset R
  rank : (Fin 4 → ℕ) × (Fin 4 → ℕ)
  family : AlignedAnchorClass 4
  template : VariableRunTemplate family M base h0
  active : template.tails i ≠ 0
  route : RelativeRunRouting P i M A window N
  rod_eq : route.region = template.rod i

def RelativeClassRunTuple.ClassRealized {nearFactor gap reach : ℕ} {P : Finset (Box 4)} {R : Box 4}
    {i : Fin 4} {M base h0 A window N : ℕ}
    (data : RelativeClassRunTuple P R i M base h0 A window N)
    (F : RegulatedFaceFamily 4 nearFactor gap) (margin : ℕ)
    (hexcl : ∀ x phase, MarkedPlaneExclusion (MacroGridFaceMarked (F.boxAt x) R phase reach margin))
    (x : FreeBinaryShift 4) (anchor : Site 4) : Prop :=
  ∃ phase : Offset R, ∃ label : ActualOwnerJointLabel F x R phase reach margin anchor,
    relativeRunPhase R phase anchor = data.phase ∧ jointLabelRankCode label.val = data.rank ∧
      (localCatalogueFamily F x R phase reach margin (hexcl x phase) anchor label).family = data.family.translate anchor

def RelativeClassRunTuple.IsRealized {nearFactor gap reach : ℕ} {P : Finset (Box 4)} {R : Box 4}
    {i : Fin 4} {M base h0 A window N : ℕ}
    (data : RelativeClassRunTuple P R i M base h0 A window N)
    (F : RegulatedFaceFamily 4 nearFactor gap) (margin : ℕ)
    (hexcl : ∀ x phase, MarkedPlaneExclusion (MacroGridFaceMarked (F.boxAt x) R phase reach margin))
    (x : FreeBinaryShift 4) (anchor : Site 4) : Prop :=
  data.ClassRealized F margin hexcl x anchor ∧ data.route.IsRealized F x anchor

theorem RelativeClassRunTuple.classRealized_congr {nearFactor gap reach : ℕ} {P : Finset (Box 4)} {R : Box 4}
    {i : Fin 4} {M base h0 A window N : ℕ}
    (data : RelativeClassRunTuple P R i M base h0 A window N)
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

theorem RelativeClassRunTuple.isRealized_congr {nearFactor gap reach : ℕ} {P : Finset (Box 4)} {R : Box 4}
    {i : Fin 4} {M base h0 A window N : ℕ}
    (data : RelativeClassRunTuple P R i M base h0 A window N)
    (F : RegulatedFaceFamily 4 nearFactor gap) (margin : ℕ)
    (hexcl : ∀ x phase, MarkedPlaneExclusion (MacroGridFaceMarked (F.boxAt x) R phase reach margin))
    (hmesh : ∀ j, (R j : ℕ) ≤ F.scale) (hwindow : reach+4*F.scale ≤ window)
    {x y : FreeBinaryShift 4} {p q : Site 4}
    (he : normalizedCoarseChartCode F window x p = normalizedCoarseChartCode F window y q) :
    data.IsRealized F margin hexcl x p ↔ data.IsRealized F margin hexcl y q :=
  and_congr (data.classRealized_congr F margin hexcl hmesh hwindow he) (data.route.isRealized_congr F he)

def optionRelativeClassRunTupleRealized {nearFactor gap reach : ℕ} {P : Finset (Box 4)} {R : Box 4}
    {i : Fin 4} {M base h0 A window N : ℕ}
    (F : RegulatedFaceFamily 4 nearFactor gap) (margin : ℕ)
    (hexcl : ∀ x phase, MarkedPlaneExclusion (MacroGridFaceMarked (F.boxAt x) R phase reach margin))
    (x : FreeBinaryShift 4) (p : Site 4) : Option (RelativeClassRunTuple P R i M base h0 A window N) → Prop
  | none => True
  | some data => data.IsRealized F margin hexcl x p

theorem exists_coherent_relative_class_run_tuple_selection
    {nearFactor gap reach : ℕ} {P : Finset (Box 4)} {R : Box 4} {i : Fin 4} {M base h0 A window N : ℕ}
    (F : RegulatedFaceFamily 4 nearFactor gap) (margin : ℕ)
    (hexcl : ∀ x phase, MarkedPlaneExclusion (MacroGridFaceMarked (F.boxAt x) R phase reach margin))
    (hmesh : ∀ j, (R j : ℕ) ≤ F.scale) (hwindow : reach+4*F.scale ≤ window)
    (Allowed : NormalizedCoarseChartCode 4 window (window+3*F.scale) →
      Option (RelativeClassRunTuple P R i M base h0 A window N) → Prop)
    (hexists : ∀ x p, ∃ data, Allowed (normalizedCoarseChartCode F window x p) data ∧
      optionRelativeClassRunTupleRealized F margin hexcl x p data) :
    ∃ selected : FreeBinaryShift 4 → Site 4 → Option (RelativeClassRunTuple P R i M base h0 A window N),
      (∀ x p, Allowed (normalizedCoarseChartCode F window x p) (selected x p) ∧
        optionRelativeClassRunTupleRealized F margin hexcl x p (selected x p)) ∧
      (∀ p, IsLocallyConstant (fun x => selected x p)) ∧
      (∀ g x p, selected (shiftFree g x) (g+p) = selected x p) ∧
      ∃ catalogue : Finset (Option (RelativeClassRunTuple P R i M base h0 A window N)), ∀ x p, selected x p ∈ catalogue := by
  apply exists_coherent_relative_chart_selection F window
    (fun x p data => Allowed (normalizedCoarseChartCode F window x p) data ∧
      optionRelativeClassRunTupleRealized F margin hexcl x p data) hexists
  intro x p y q he data
  rw [he]
  apply and_congr Iff.rfl
  cases data with
  | none => rfl
  | some data => exact data.isRealized_congr F margin hexcl hmesh hwindow he

theorem RelativeClassRunTuple.actual_interval_length {P : Finset (Box 4)} {R : Box 4}
    {i : Fin 4} {M base h0 A window N : ℕ}
    (data : RelativeClassRunTuple P R i M base h0 A window N) (anchor : Site 4) :
    (data.route.region.translate anchor).upper i = (data.route.region.translate anchor).lower i+
      ((M*data.template.tails i : ℕ) : ℤ) := by
  have h := data.template.rod_normal_length i
  rw [← data.rod_eq] at h
  change anchor i+data.route.region.upper i = anchor i+data.route.region.lower i+_
  omega

theorem RelativeClassRunTuple.positive_packets_on_actual_interval
    {nearFactor gap reach : ℕ} {P : Finset (Box 4)} {R : Box 4} {i : Fin 4} {M base h0 A window N : ℕ}
    (data : RelativeClassRunTuple P R i M base h0 A window N)
    (F : RegulatedFaceFamily 4 nearFactor gap) (margin : ℕ)
    (hexcl : ∀ x phase, MarkedPlaneExclusion (MacroGridFaceMarked (F.boxAt x) R phase reach margin))
    (x : FreeBinaryShift 4) (anchor : Site 4) (hreal : data.IsRealized F margin hexcl x anchor)
    (hP : TwoAxisCondition P) (a : ℕ) (hMpos : 0 < M) (ha : 0 < a) (haM : Nat.ModEq M a 1)
    (hM : ∀ R ∈ P, ∀ j : Fin 4, (R j : ℕ) ∣ M)
    (D E : Fin data.route.count) (negative : Bool) (axes : Fin 3 ≃ Fin 3) (level : ℤ) :
    ∃ m ≤ normalizedActualRunPositivePacketBound P hP i M a A hMpos ha haM hM,
      ∀ origin gap, Nonempty (CenteredPositiveRunPacket P i axes M a hM
        (projectedAxisShift (deleteAxisPalette P i) (axes 0) (-level)
          (signedRunTransfer negative ((data.route.routing F x anchor hreal.2).weight D E))) origin gap
        ((data.route.region.translate anchor).lower i) (M*data.template.tails i) (dvd_mul_right M _) m) := by
  obtain ⟨m, hm, hpacket⟩ := data.route.positive_packet_requests F x anchor hreal.2 hP a hMpos ha haM hM D E negative axes level
  exact ⟨m, hm, fun origin gap => hpacket origin gap _ _ (dvd_mul_right M _)⟩

end ContinuousRectangleTilings
