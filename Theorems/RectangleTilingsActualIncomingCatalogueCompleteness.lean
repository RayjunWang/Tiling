import Theorems.RectangleTilingsActualCurrentSupport

/-!
# Completeness of the literal incoming selected-class catalogue

Every selected canonical class whose real source is in the incoming
chart is represented by an actual phase and joint label in that
catalogue. This is stronger than its previously proved injection.
-/

set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section

namespace ContinuousRectangleTilings

open scoped BigOperators Classical

section

variable {nearFactor gap reach : ℕ} {P : Finset (Box 4)} {R : Box 4}
    {M base h0 A window N : ℕ}
    (F : RegulatedFaceFamily 4 nearFactor gap) (margin : ℕ)
    (hexcl : ∀ x phase, MarkedPlaneExclusion (MacroGridFaceMarked (F.boxAt x) R phase reach margin))
    (selected : WholeClassSelectorFamily P R M base h0 A window N)
    (hvalid : ∀ phase rank x p, WholeClassProfileSelectionValid F margin hexcl phase rank x p (selected phase rank x p))
    (x : FreeBinaryShift 4) (reference : Site 4)

theorem exists_incomingSelectedClass_of_actual_label
    (phase : Offset R) (source : Site 4) (D : HalfOpenLatticeBox 4)
    (hD : D ∈ nearbyAssignedBoxes F x 5 reference) (hlower : D.lower = source)
    (label : ActualOwnerJointLabel F x R phase reach margin source) :
    ∃ r : IncomingSelectedClassIndex (R := R) (reach := reach) F margin x reference,
      (incomingSelectedClass F margin hexcl selected hvalid x reference r).val =
        (source, relativeRunPhase R phase source, jointLabelRankCode label.val) := by
  subst source
  exact ⟨⟨phase, ⟨D, hD⟩, label⟩, rfl⟩

include hvalid in
theorem selectedWholeClass_has_actual_label (cls : SelectedWholeClassIndex F selected x) :
    ∃ phase : Offset R, ∃ label : ActualOwnerJointLabel F x R phase reach margin cls.val.1,
      relativeRunPhase R phase cls.val.1 = cls.val.2.1 ∧ jointLabelRankCode label.val = cls.val.2.2 := by
  obtain ⟨data, hs⟩ := cls.property.2
  have hv := hvalid cls.val.2.1 cls.val.2.2 x cls.val.1
  rw [hs] at hv
  obtain ⟨phase, label, hp, hr, _⟩ := hv.1.1
  exact ⟨phase, label, hp.trans hv.2.1, hr.trans hv.2.2⟩

theorem mem_incomingSelectedClassCatalogue_iff
    (cls : SelectedWholeClassIndex F selected x) :
    cls ∈ incomingSelectedClassCatalogue F margin hexcl selected hvalid x reference ↔
      F.boxAt x cls.val.1 ∈ nearbyAssignedBoxes F x 5 reference := by
  constructor
  · exact mem_incomingSelectedClassCatalogue_source F margin hexcl selected hvalid x reference
  · intro hsource
    obtain ⟨phase, label, hp, hr⟩ := selectedWholeClass_has_actual_label F margin hexcl selected hvalid x cls
    obtain ⟨r, he⟩ := exists_incomingSelectedClass_of_actual_label F margin hexcl selected hvalid x reference
      phase cls.val.1 (F.boxAt x cls.val.1) hsource cls.property.1 label
    have hcls : incomingSelectedClass F margin hexcl selected hvalid x reference r = cls := by
      apply Subtype.ext
      rw [he, hp, hr]
    exact Finset.mem_image.mpr ⟨r, Finset.mem_univ _, hcls⟩

end

end ContinuousRectangleTilings
