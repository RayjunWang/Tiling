import Theorems.RectangleTilingsSelectedActualMacroCurrent

/-!
# Exact finite incoming class catalogues and compact request reindexing

Real incoming source boxes, actual phases and actual joint labels embed
without repetitions into the canonical selected class type. The compact
request equivalence reindexes their entire finite vector sum exactly.
-/

set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section

namespace ContinuousRectangleTilings

open scoped BigOperators Classical

section

variable {nearFactor gap reach : ℕ} {P : Finset (Box 4)} {R : Box 4} {M base h0 A window N : ℕ}
    (F : RegulatedFaceFamily 4 nearFactor gap) (margin : ℕ)
    (hexcl : ∀ x phase, MarkedPlaneExclusion (MacroGridFaceMarked (F.boxAt x) R phase reach margin))
    (selected : WholeClassSelectorFamily P R M base h0 A window N)
    (hvalid : ∀ phase rank x p, WholeClassProfileSelectionValid F margin hexcl phase rank x p (selected phase rank x p))
    (x : FreeBinaryShift 4) (reference : Site 4)

abbrev IncomingSelectedClassIndex :=
  Σ phase : Offset R, Σ D : ↥(nearbyAssignedBoxes F x 5 reference),
    ActualOwnerJointLabel F x R phase reach margin D.val.lower

def incomingSelectedClass
    (r : IncomingSelectedClassIndex (R := R) (reach := reach) F margin x reference) :
    SelectedWholeClassIndex F selected x := by
  have href := nearbyAssignedBoxes_lower_reference F x 5 reference r.2.1.property
  have hcan : (F.boxAt x r.2.1.val.lower).lower = r.2.1.val.lower := congrArg HalfOpenLatticeBox.lower href
  refine ⟨(r.2.1.val.lower, relativeRunPhase R r.1 r.2.1.val.lower, jointLabelRankCode r.2.2.val), hcan, ?_⟩
  obtain ⟨data, hdata, _⟩ :=
    actual_label_has_selected_whole_class F margin hexcl selected hvalid x r.1 r.2.1.val.lower r.2.2
  exact ⟨data, hdata⟩

theorem incomingSelectedClass_injective :
    Function.Injective (incomingSelectedClass F margin hexcl selected hvalid x reference) := by
  rintro ⟨phase, D, label⟩ ⟨phase', E, label'⟩ he
  have hsrc := congrArg (fun c : SelectedWholeClassIndex F selected x => c.val.1) he
  have hphase := congrArg (fun c : SelectedWholeClassIndex F selected x => c.val.2.1) he
  have hrank := congrArg (fun c : SelectedWholeClassIndex F selected x => c.val.2.2) he
  change D.val.lower = E.val.lower at hsrc
  have hD : D = E := by
    apply Subtype.ext
    have hd := nearbyAssignedBoxes_lower_reference F x 5 reference D.property
    have he := nearbyAssignedBoxes_lower_reference F x 5 reference E.property
    exact hd.symm.trans ((congrArg (F.boxAt x) hsrc).trans he)
  subst E
  change relativeRunPhase R phase D.val.lower = relativeRunPhase R phase' D.val.lower at hphase
  have hp : phase = phase' := relativeRunPhase_injective R D.val.lower hphase
  subst phase'
  change jointLabelRankCode label.val = jointLabelRankCode label'.val at hrank
  have hl : label = label' := Subtype.ext (jointLabelRankCode_injective hrank)
  subst label'
  rfl

def incomingSelectedClassCatalogue : Finset (SelectedWholeClassIndex F selected x) :=
  Finset.univ.image (incomingSelectedClass F margin hexcl selected hvalid x reference)

theorem mem_incomingSelectedClassCatalogue_source
    {cls : SelectedWholeClassIndex F selected x}
    (hc : cls ∈ incomingSelectedClassCatalogue F margin hexcl selected hvalid x reference) :
    F.boxAt x cls.val.1 ∈ nearbyAssignedBoxes F x 5 reference := by
  obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hc
  change F.boxAt x r.2.1.val.lower ∈ _
  rw [nearbyAssignedBoxes_lower_reference F x 5 reference r.2.1.property]
  exact r.2.1.property

theorem sum_incomingSelectedClassCatalogue {G : Type*} [AddCommMonoid G]
    (f : SelectedWholeClassIndex F selected x → G) :
    (∑ cls ∈ incomingSelectedClassCatalogue F margin hexcl selected hvalid x reference, f cls) =
      ∑ r : IncomingSelectedClassIndex (R := R) (reach := reach) F margin x reference,
        f (incomingSelectedClass F margin hexcl selected hvalid x reference r) := by
  unfold incomingSelectedClassCatalogue
  rw [Finset.sum_image (fun r _ s _ he => incomingSelectedClass_injective F margin hexcl selected hvalid x reference he)]

def incomingCompactRequestCatalogue {meshBound : ℕ}
    (hmesh : ∀ j, (R j : ℕ) ≤ meshBound) (hreach : 2 * meshBound ≤ reach)
    (hscale : ∀ j, (R j : ℕ) ≤ F.scale) :
    Finset (ChosenCompactRequestIndex (reach := reach) F margin selected x) :=
  (incomingSelectedClassCatalogue F margin hexcl selected hvalid x reference).map
    (compactRequestEquivSelectedClass F margin selected x hexcl hmesh hreach hscale hvalid).symm.toEmbedding

theorem sum_incomingCompactRequestCatalogue {G : Type*} [AddCommMonoid G] {meshBound : ℕ}
    (hmesh : ∀ j, (R j : ℕ) ≤ meshBound) (hreach : 2 * meshBound ≤ reach)
    (hscale : ∀ j, (R j : ℕ) ≤ F.scale) (f : SelectedWholeClassIndex F selected x → G) :
    (∑ r ∈ incomingCompactRequestCatalogue F margin hexcl selected hvalid x reference hmesh hreach hscale,
      f (compactRequestSelectedClass (reach := reach) F margin selected x r)) =
      ∑ r : IncomingSelectedClassIndex (R := R) (reach := reach) F margin x reference,
        f (incomingSelectedClass F margin hexcl selected hvalid x reference r) := by
  unfold incomingCompactRequestCatalogue
  rw [Finset.sum_map]
  have he (cls : SelectedWholeClassIndex F selected x) :
      compactRequestSelectedClass (reach := reach) F margin selected x
        ((compactRequestEquivSelectedClass F margin selected x hexcl hmesh hreach hscale hvalid).symm cls) = cls :=
    (compactRequestEquivSelectedClass F margin selected x hexcl hmesh hreach hscale hvalid).apply_symm_apply cls
  simp only [Equiv.toEmbedding_apply, he]
  exact sum_incomingSelectedClassCatalogue F margin hexcl selected hvalid x reference f

end

end ContinuousRectangleTilings
