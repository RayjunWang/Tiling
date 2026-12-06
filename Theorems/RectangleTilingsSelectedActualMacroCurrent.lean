import Theorems.RectangleTilingsCompactRequestClassEquiv
import Theorems.RectangleTilingsTaggedCatalogueCurrent

/-!
# The exact all-phase macrocurrent of the coherently selected classes

Actual labels force a `some` output of the whole-class selector. Relative
phase and numerical joint ranks identify its literal family uniquely.
The full signed macrocurrent therefore uses exactly those selected cores
and selected rods, without an independent template-choice premise.
-/

set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section

namespace ContinuousRectangleTilings

open scoped BigOperators Classical

theorem actual_label_has_selected_whole_class
    {nearFactor gap reach : ℕ} {P : Finset (Box 4)} {R : Box 4} {M base h0 A window N : ℕ}
    (F : RegulatedFaceFamily 4 nearFactor gap) (margin : ℕ)
    (hexcl : ∀ x phase, MarkedPlaneExclusion (MacroGridFaceMarked (F.boxAt x) R phase reach margin))
    (selected : WholeClassSelectorFamily P R M base h0 A window N)
    (hvalid : ∀ phase rank x p, WholeClassProfileSelectionValid F margin hexcl phase rank x p (selected phase rank x p))
    (x : FreeBinaryShift 4) (phase : Offset R) (source : Site 4)
    (label : ActualOwnerJointLabel F x R phase reach margin source) :
    ∃ data : WholeClassRunTuple P R M base h0 A window N,
      selected (relativeRunPhase R phase source) (jointLabelRankCode label.val) x source = some data ∧
      data.IsRealized F margin hexcl x source ∧
      data.phase = relativeRunPhase R phase source ∧ data.rank = jointLabelRankCode label.val ∧
      (localCatalogueFamily F x R phase reach margin (hexcl x phase) source label).family =
        data.family.translate source := by
  have hv := hvalid (relativeRunPhase R phase source) (jointLabelRankCode label.val) x source
  cases hs : selected (relativeRunPhase R phase source) (jointLabelRankCode label.val) x source with
  | none =>
    rw [hs] at hv
    exact False.elim (hv ⟨phase, label, rfl, rfl⟩)
  | some data =>
    rw [hs] at hv
    obtain ⟨real, hphase, hrank⟩ := hv
    obtain ⟨phase', label', hp, hr, hf⟩ := real.1
    have hph : phase' = phase := relativeRunPhase_injective R source (hp.trans hphase)
    subst phase'
    have hl : label' = label := Subtype.ext (jointLabelRankCode_injective (hr.trans hrank))
    subst label'
    exact ⟨data, rfl, real, hphase, hrank, hf⟩

def selectedActualClassData
    {nearFactor gap reach : ℕ} {P : Finset (Box 4)} {R : Box 4} {M base h0 A window N : ℕ}
    (F : RegulatedFaceFamily 4 nearFactor gap) (margin : ℕ)
    (hexcl : ∀ x phase, MarkedPlaneExclusion (MacroGridFaceMarked (F.boxAt x) R phase reach margin))
    (selected : WholeClassSelectorFamily P R M base h0 A window N)
    (hvalid : ∀ phase rank x p, WholeClassProfileSelectionValid F margin hexcl phase rank x p (selected phase rank x p))
    (x : FreeBinaryShift 4) (phase : Offset R) (source : Site 4)
    (label : ActualOwnerJointLabel F x R phase reach margin source) :
    WholeClassRunTuple P R M base h0 A window N :=
  (actual_label_has_selected_whole_class F margin hexcl selected hvalid x phase source label).choose

theorem selected_actual_class_core_run_vector
    {nearFactor gap meshBound reach : ℕ} {P : Finset (Box 4)} {R : Box 4} {M base h0 A window N : ℕ}
    (F : RegulatedFaceFamily 4 nearFactor gap) (margin : ℕ)
    (hexcl : ∀ x phase, MarkedPlaneExclusion (MacroGridFaceMarked (F.boxAt x) R phase reach margin))
    (selected : WholeClassSelectorFamily P R M base h0 A window N)
    (hvalid : ∀ phase rank x p, WholeClassProfileSelectionValid F margin hexcl phase rank x p (selected phase rank x p))
    (hmesh : ∀ i, (R i : ℕ) ≤ meshBound) (hreach : 2 * meshBound ≤ reach)
    (hP : TwoAxisCondition P) (hM : ∀ C ∈ P, ∀ i : Fin 4, (C i : ℕ) ∣ M)
    (x : FreeBinaryShift 4) (phase : Offset R) (source : Site 4)
    (label : ActualOwnerJointLabel F x R phase reach margin source) (H : HalfOpenLatticeBox 4) :
    let data := selectedActualClassData F margin hexcl selected hvalid x phase source label
    actualCarrierVector F x P (runGeometryCells
      (runGeometryBox (source + data.family.origin) data.template.core)) H +
      (∑ i : Fin 4, actualCarrierVector F x P (runGeometryCells ((data.template.rod i).translate source)) H) =
    actualCarrierVector F x P (runGeometryCells
      (localCatalogueFamily F x R phase reach margin (hexcl x phase) source label).family.assembledBox) H := by
  let data := selectedActualClassData F margin hexcl selected hvalid x phase source label
  have hs := (actual_label_has_selected_whole_class F margin hexcl selected hvalid x phase source label).choose_spec
  have hfamily : (localCatalogueFamily F x R phase reach margin (hexcl x phase) source label).family =
      data.family.translate source := hs.2.2.2.2
  obtain ⟨template, hcore, _, hrod⟩ := data.template.exists_of_eq_translate hfamily
  have hv := congrFun (actual_carrier_vector_core_add_rods F x R phase reach margin (hexcl x phase)
    source label hmesh hreach template hP hM) H
  have horigin : (localCatalogueFamily F x R phase reach margin (hexcl x phase) source label).family.origin =
      source + data.family.origin := congrArg AlignedAnchorClass.origin hfamily
  rw [horigin, hcore] at hv
  simp_rw [hrod] at hv
  exact hv.symm

theorem signed_tagged_selected_actual_core_run_current
    {nearFactor gap meshBound reach margin M base h0 A window N : ℕ}
    (F : RegulatedFaceFamily 4 nearFactor gap) (x : FreeBinaryShift 4)
    (palette P : Finset (Box 4)) (a b : ℕ+) (c : Box 4 → ℤ)
    (hweights : (∑ R ∈ palette, ∑ e : MacroVariant 4,
      (c R * macroVariantWeight e) * (volume (expandedBox a b R e) : ℤ)) = 1)
    (hmesh : ∀ tag : MacroCoefficientCopy palette c, ∀ i, (tag.box a b i : ℕ) ≤ meshBound)
    (hscale : meshBound ≤ F.scale) (hreach : 2 * meshBound ≤ reach)
    (hexcl : ∀ (x : FreeBinaryShift 4) (tag : MacroCoefficientCopy palette c) (phase : Offset (tag.box a b)),
      MarkedPlaneExclusion (MacroGridFaceMarked (F.boxAt x) (tag.box a b) phase reach margin))
    (selected : ∀ tag : MacroCoefficientCopy palette c, WholeClassSelectorFamily P (tag.box a b) M base h0 A window N)
    (hvalid : ∀ tag phase rank x p,
      WholeClassProfileSelectionValid F margin (fun x phase => hexcl x tag phase) phase rank x p
        (selected tag phase rank x p))
    (hP : TwoAxisCondition P) (hM : ∀ C ∈ P, ∀ i : Fin 4, (C i : ℕ) ∣ M) (reference : Site 4) :
    (∑ tag : MacroCoefficientCopy palette c, ∑ phase : Offset (tag.box a b),
      ∑ D ∈ nearbyAssignedBoxes F x 5 reference,
        ∑ q : LocalClassIndex F x (tag.box a b) phase reach margin D.lower,
          let data := selectedActualClassData F margin (fun x phase => hexcl x tag phase)
            (selected tag) (hvalid tag) x phase D.lower q
          tag.sign •
            (actualCarrierVector F x P (runGeometryCells
              (runGeometryBox (D.lower + data.family.origin) data.template.core)) (F.boxAt x reference) +
              ∑ i : Fin 4, actualCarrierVector F x P
                (runGeometryCells ((data.template.rod i).translate D.lower)) (F.boxAt x reference))) =
      finiteRegionCharge P (runGeometryCells (F.boxAt x reference)) := by
  have hreplace (tag : MacroCoefficientCopy palette c) (phase : Offset (tag.box a b))
      (source : Site 4) (q : LocalClassIndex F x (tag.box a b) phase reach margin source) :=
    selected_actual_class_core_run_vector F margin (fun x phase => hexcl x tag phase)
      (selected tag) (hvalid tag) (hmesh tag) hreach hP hM x phase source q (F.boxAt x reference)
  simp_rw [hreplace]
  exact signed_tagged_actual_family_current F x palette P a b c hweights hmesh hscale (hexcl x) reference

end ContinuousRectangleTilings
