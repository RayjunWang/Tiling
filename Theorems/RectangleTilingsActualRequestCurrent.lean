import Theorems.RectangleTilingsActualIncomingCatalogueCompleteness

/-!
# Exact tagged current on the actual incoming request catalogues

The compact-class and nonzero-edge equivalences reindex literal physical
vectors without changing their supports or signs. Outer coefficient
copies, phases, class ranks and both directed edge slots remain present.
-/

set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section

namespace ContinuousRectangleTilings

open scoped BigOperators Classical

section

variable {nearFactor gap : ℕ} {P : Finset (Box 4)} {R : Box 4} {M base h0 A window N : ℕ}
    {F : RegulatedFaceFamily 4 nearFactor gap} {selected : WholeClassSelectorFamily P R M base h0 A window N}
    {x : FreeBinaryShift 4}

def SelectedWholeClassIndex.data (cls : SelectedWholeClassIndex F selected x) :
    WholeClassRunTuple P R M base h0 A window N := cls.property.2.choose

theorem SelectedWholeClassIndex.selected_eq (cls : SelectedWholeClassIndex F selected x) :
    selected cls.val.2.1 cls.val.2.2 x cls.val.1 = some cls.data := cls.property.2.choose_spec

def SelectedWholeClassIndex.coreVector (negative : Bool) (cls : SelectedWholeClassIndex F selected x)
    (H : HalfOpenLatticeBox 4) : RectangleChargeRing P :=
  signedRunTransfer negative (actualCarrierVector F x P (runGeometryCells
    (runGeometryBox (cls.val.1 + cls.data.family.origin) cls.data.template.core)) H)

def SelectedNonzeroRunEdgeIndex.ownerVector
    (hM : ∀ C ∈ P, ∀ j : Fin 4, (C j : ℕ) ∣ M) (negative : Bool)
    (e : SelectedNonzeroRunEdgeIndex F selected x) (H : HalfOpenLatticeBox 4) : RectangleChargeRing P :=
  e.data.physicalEdgeVector hM negative e.source e.edge H

end

section

variable {nearFactor gap reach : ℕ} {P : Finset (Box 4)} {R : Box 4} {M base h0 A window N : ℕ}
    (F : RegulatedFaceFamily 4 nearFactor gap) (margin : ℕ)
    (hexcl : ∀ x phase, MarkedPlaneExclusion (MacroGridFaceMarked (F.boxAt x) R phase reach margin))
    (selected : WholeClassSelectorFamily P R M base h0 A window N)
    (hvalid : ∀ phase rank x p, WholeClassProfileSelectionValid F margin hexcl phase rank x p (selected phase rank x p))
    (x : FreeBinaryShift 4) (reference : Site 4)

theorem incomingSelectedClass_data
    (r : IncomingSelectedClassIndex (R := R) (reach := reach) F margin x reference) :
    (incomingSelectedClass F margin hexcl selected hvalid x reference r).data =
      selectedActualClassData F margin hexcl selected hvalid x r.1 r.2.1.val.lower r.2.2 := by
  have hs := (actual_label_has_selected_whole_class F margin hexcl selected hvalid x r.1 r.2.1.val.lower r.2.2).choose_spec.1
  exact Option.some.inj ((incomingSelectedClass F margin hexcl selected hvalid x reference r).selected_eq.symm.trans hs)

theorem incomingSelectedClass_coreVector (negative : Bool)
    (r : IncomingSelectedClassIndex (R := R) (reach := reach) F margin x reference) (H : HalfOpenLatticeBox 4) :
    (incomingSelectedClass F margin hexcl selected hvalid x reference r).coreVector negative H =
      let data := selectedActualClassData F margin hexcl selected hvalid x r.1 r.2.1.val.lower r.2.2
      signedRunTransfer negative (actualCarrierVector F x P (runGeometryCells
        (runGeometryBox (r.2.1.val.lower + data.family.origin) data.template.core)) H) := by
  unfold SelectedWholeClassIndex.coreVector
  rw [incomingSelectedClass_data F margin hexcl selected hvalid x reference r]
  rfl

theorem incoming_catalogue_core_edge_current
    (hM : ∀ C ∈ P, ∀ j : Fin 4, (C j : ℕ) ∣ M) (negative : Bool) (H : HalfOpenLatticeBox 4) :
    (∑ cls ∈ incomingSelectedClassCatalogue F margin hexcl selected hvalid x reference, cls.coreVector negative H) +
      (∑ e ∈ incomingSelectedRunEdgeCatalogue F margin hexcl selected hvalid x reference, e.ownerVector hM negative H) =
      ∑ phase : Offset R, ∑ D ∈ nearbyAssignedBoxes F x 5 reference,
        ∑ q : LocalClassIndex F x R phase reach margin D.lower,
          let data := selectedActualClassData F margin hexcl selected hvalid x phase D.lower q
          signedRunTransfer negative (actualCarrierVector F x P (runGeometryCells
            (runGeometryBox (D.lower + data.family.origin) data.template.core)) H) +
            ∑ e : NonzeroChosenRunEdge data, data.physicalEdgeVector hM negative D.lower e.val H := by
  rw [sum_incomingSelectedClassCatalogue, sum_incomingSelectedRunEdgeCatalogue]
  rw [Fintype.sum_sigma (fun r : IncomingSelectedRunEdgeIndex F margin hexcl selected hvalid x reference =>
    (incomingSelectedRunEdge F margin hexcl selected hvalid x reference r).ownerVector hM negative H)]
  rw [← Finset.sum_add_distrib]
  have hterm (r : IncomingSelectedClassIndex (R := R) (reach := reach) F margin x reference) :
      (incomingSelectedClass F margin hexcl selected hvalid x reference r).coreVector negative H +
        (∑ e : NonzeroChosenRunEdge (selectedActualClassData F margin hexcl selected hvalid x r.1 r.2.1.val.lower r.2.2),
          (incomingSelectedRunEdge F margin hexcl selected hvalid x reference ⟨r, e⟩).ownerVector hM negative H) =
        let data := selectedActualClassData F margin hexcl selected hvalid x r.1 r.2.1.val.lower r.2.2
        signedRunTransfer negative (actualCarrierVector F x P (runGeometryCells
          (runGeometryBox (r.2.1.val.lower + data.family.origin) data.template.core)) H) +
          ∑ e : NonzeroChosenRunEdge data, data.physicalEdgeVector hM negative r.2.1.val.lower e.val H := by
    rw [incomingSelectedClass_coreVector]
    rfl
  simp_rw [hterm]
  rw [Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro phase _
  rw [Fintype.sum_sigma]
  exact Finset.sum_coe_sort (nearbyAssignedBoxes F x 5 reference) (fun D =>
    ∑ q : LocalClassIndex F x R phase reach margin D.lower,
      let data := selectedActualClassData F margin hexcl selected hvalid x phase D.lower q
      signedRunTransfer negative (actualCarrierVector F x P (runGeometryCells
        (runGeometryBox (D.lower + data.family.origin) data.template.core)) H) +
        ∑ e : NonzeroChosenRunEdge data, data.physicalEdgeVector hM negative D.lower e.val H)

end

theorem signed_tagged_incoming_request_catalogue_current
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
    (hP : TwoAxisCondition P) (hMpos : 0 < M)
    (hM : ∀ C ∈ P, ∀ i : Fin 4, (C i : ℕ) ∣ M) (reference : Site 4) :
    (∑ tag : MacroCoefficientCopy palette c,
      ((∑ r ∈ incomingCompactRequestCatalogue F margin (fun x phase => hexcl x tag phase)
        (selected tag) (hvalid tag) x reference (hmesh tag) hreach (fun i => (hmesh tag i).trans hscale),
        (compactRequestSelectedClass (reach := reach) F margin (selected tag) x r).coreVector tag.negative (F.boxAt x reference)) +
      (∑ r ∈ incomingOriginalRunRequestCatalogue F margin (fun x phase => hexcl x tag phase)
        (selected tag) (hvalid tag) x reference (hmesh tag) hreach (fun i => (hmesh tag i).trans hscale),
        (runRequestEquivSelectedNonzeroEdge F margin (selected tag) x (fun x phase => hexcl x tag phase)
          (hmesh tag) hreach (fun i => (hmesh tag i).trans hscale) (hvalid tag) r).ownerVector hM tag.negative (F.boxAt x reference)))) =
      finiteRegionCharge P (runGeometryCells (F.boxAt x reference)) := by
  have hcompact (tag : MacroCoefficientCopy palette c) :=
    sum_incomingCompactRequestCatalogue F margin (fun x phase => hexcl x tag phase) (selected tag) (hvalid tag)
      x reference (hmesh tag) hreach (fun i => (hmesh tag i).trans hscale)
      (fun cls => cls.coreVector tag.negative (F.boxAt x reference))
  have hrun (tag : MacroCoefficientCopy palette c) :=
    sum_incomingOriginalRunRequestCatalogue F margin (fun x phase => hexcl x tag phase) (selected tag) (hvalid tag)
      x reference (hmesh tag) hreach (fun i => (hmesh tag i).trans hscale)
      (fun e => e.ownerVector hM tag.negative (F.boxAt x reference))
  simp_rw [hcompact, hrun]
  have hclasses (tag : MacroCoefficientCopy palette c) :=
    (sum_incomingSelectedClassCatalogue F margin (fun x phase => hexcl x tag phase) (selected tag) (hvalid tag)
      x reference (fun cls => cls.coreVector tag.negative (F.boxAt x reference))).symm
  have hedges (tag : MacroCoefficientCopy palette c) :=
    (sum_incomingSelectedRunEdgeCatalogue F margin (fun x phase => hexcl x tag phase) (selected tag) (hvalid tag)
      x reference (fun e => e.ownerVector hM tag.negative (F.boxAt x reference))).symm
  simp_rw [hclasses, hedges, incoming_catalogue_core_edge_current]
  exact signed_tagged_selected_actual_core_edge_current F x palette P a b c hweights hmesh hscale hreach
    hexcl selected hvalid hP hMpos hM reference

end ContinuousRectangleTilings
