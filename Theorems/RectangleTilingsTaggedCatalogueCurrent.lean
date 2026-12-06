import Theorems.RectangleTilingsOwnerCatalogueMacroCurrent

/-!
# Complete signed all-phase current through actual compact/run catalogues

Every coefficient copy, phase, real incoming source owner and real joint
class remains in the sum. The same identity holds after each actual class
is replaced by its literal bounded core and four literal one-axis rods.
-/

set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section

namespace ContinuousRectangleTilings

open scoped BigOperators Classical

theorem sum_signed_macro_phase_copies_constant {d : ℕ} {A : Type*} [AddCommGroup A]
    (palette : Finset (Box d)) (a b : ℕ+) (c : Box d → ℤ)
    (hweights : (∑ R ∈ palette, ∑ e : MacroVariant d,
      (c R * macroVariantWeight e) * (volume (expandedBox a b R e) : ℤ)) = 1) (value : A) :
    (∑ tag : MacroCoefficientCopy palette c, ∑ _phase : Offset (tag.box a b), tag.sign • value) = value := by
  rw [sum_macroCoefficientCopies palette a b c (fun _ _ _ => value)]
  simp only [← Finset.sum_smul]
  rw [sum_all_phase_macro_weights palette a b c hweights, one_smul]

theorem signed_tagged_actual_family_current
    {d nearFactor gap meshBound reach margin : ℕ}
    (F : RegulatedFaceFamily d nearFactor gap) (x : FreeBinaryShift d)
    (palette P : Finset (Box d)) (a b : ℕ+) (c : Box d → ℤ)
    (hweights : (∑ R ∈ palette, ∑ e : MacroVariant d,
      (c R * macroVariantWeight e) * (volume (expandedBox a b R e) : ℤ)) = 1)
    (hmesh : ∀ tag : MacroCoefficientCopy palette c, ∀ i, (tag.box a b i : ℕ) ≤ meshBound)
    (hscale : meshBound ≤ F.scale)
    (hexcl : ∀ (tag : MacroCoefficientCopy palette c) (phase : Offset (tag.box a b)),
      MarkedPlaneExclusion (MacroGridFaceMarked (F.boxAt x) (tag.box a b) phase reach margin))
    (reference : Site d) :
    (∑ tag : MacroCoefficientCopy palette c, ∑ phase : Offset (tag.box a b),
      ∑ D ∈ nearbyAssignedBoxes F x 5 reference,
        ∑ q : LocalClassIndex F x (tag.box a b) phase reach margin D.lower,
          tag.sign • actualCarrierVector F x P
            (runGeometryCells (localCatalogueFamily F x (tag.box a b) phase reach margin
              (hexcl tag phase) D.lower q).family.assembledBox) (F.boxAt x reference)) =
      finiteRegionCharge P (runGeometryCells (F.boxAt x reference)) := by
  have hphase (tag : MacroCoefficientCopy palette c) (phase : Offset (tag.box a b)) :
      (∑ D ∈ nearbyAssignedBoxes F x 5 reference,
        ∑ q : LocalClassIndex F x (tag.box a b) phase reach margin D.lower,
          tag.sign • actualCarrierVector F x P
            (runGeometryCells (localCatalogueFamily F x (tag.box a b) phase reach margin
              (hexcl tag phase) D.lower q).family.assembledBox) (F.boxAt x reference)) =
        tag.sign • finiteRegionCharge P (runGeometryCells (F.boxAt x reference)) := by
    have h := incoming_actual_family_current F x (tag.box a b) phase (hexcl tag phase)
      (hmesh tag) hscale P reference
    simpa only [Finset.smul_sum] using congrArg (fun value => tag.sign • value) h
  simp_rw [hphase]
  exact sum_signed_macro_phase_copies_constant palette a b c hweights _

/-- All signed original macro phases and all real owner classes conserve
their complete incidence vector after the literal core/rod compression. -/
theorem signed_tagged_actual_core_run_current
    {nearFactor gap meshBound reach margin M base h0 : ℕ}
    (F : RegulatedFaceFamily 4 nearFactor gap) (x : FreeBinaryShift 4)
    (palette P : Finset (Box 4)) (a b : ℕ+) (c : Box 4 → ℤ)
    (hweights : (∑ R ∈ palette, ∑ e : MacroVariant 4,
      (c R * macroVariantWeight e) * (volume (expandedBox a b R e) : ℤ)) = 1)
    (hmesh : ∀ tag : MacroCoefficientCopy palette c, ∀ i, (tag.box a b i : ℕ) ≤ meshBound)
    (hscale : meshBound ≤ F.scale) (hreach : 2 * meshBound ≤ reach)
    (hexcl : ∀ (tag : MacroCoefficientCopy palette c) (phase : Offset (tag.box a b)),
      MarkedPlaneExclusion (MacroGridFaceMarked (F.boxAt x) (tag.box a b) phase reach margin))
    (hP : TwoAxisCondition P) (hM : ∀ R ∈ P, ∀ i : Fin 4, (R i : ℕ) ∣ M)
    (template : ∀ (tag : MacroCoefficientCopy palette c) (phase : Offset (tag.box a b)) (source : Site 4)
      (q : LocalClassIndex F x (tag.box a b) phase reach margin source),
      VariableRunTemplate (localCatalogueFamily F x (tag.box a b) phase reach margin
        (hexcl tag phase) source q).family M base h0)
    (reference : Site 4) :
    (∑ tag : MacroCoefficientCopy palette c, ∑ phase : Offset (tag.box a b),
      ∑ D ∈ nearbyAssignedBoxes F x 5 reference,
        ∑ q : LocalClassIndex F x (tag.box a b) phase reach margin D.lower,
          tag.sign •
            (actualCarrierVector F x P
              (runGeometryCells (runGeometryBox
                (localCatalogueFamily F x (tag.box a b) phase reach margin (hexcl tag phase) D.lower q).family.origin
                (template tag phase D.lower q).core)) (F.boxAt x reference) +
              ∑ i : Fin 4, actualCarrierVector F x P
                (runGeometryCells ((template tag phase D.lower q).rod i)) (F.boxAt x reference))) =
      finiteRegionCharge P (runGeometryCells (F.boxAt x reference)) := by
  have hreplace (tag : MacroCoefficientCopy palette c) (phase : Offset (tag.box a b))
      (source : Site 4) (q : LocalClassIndex F x (tag.box a b) phase reach margin source) :
      actualCarrierVector F x P
        (runGeometryCells (runGeometryBox
          (localCatalogueFamily F x (tag.box a b) phase reach margin (hexcl tag phase) source q).family.origin
          (template tag phase source q).core)) (F.boxAt x reference) +
        (∑ i : Fin 4, actualCarrierVector F x P
          (runGeometryCells ((template tag phase source q).rod i)) (F.boxAt x reference)) =
        actualCarrierVector F x P
          (runGeometryCells (localCatalogueFamily F x (tag.box a b) phase reach margin
            (hexcl tag phase) source q).family.assembledBox) (F.boxAt x reference) := by
    exact (congrFun (actual_carrier_vector_core_add_rods F x (tag.box a b) phase reach margin
      (hexcl tag phase) source q (hmesh tag) hreach (template tag phase source q) hP hM)
        (F.boxAt x reference)).symm
  simp_rw [hreplace]
  exact signed_tagged_actual_family_current F x palette P a b c hweights hmesh hscale hexcl reference

end ContinuousRectangleTilings
