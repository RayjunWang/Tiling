import Theorems.RectangleTilingsActualRequestCurrent

/-!
# Completeness of incoming selected nonzero-edge catalogues

The source, actual phase, numerical class rank and both directed physical
owners identify each edge. Every selected edge whose real source is in
the incoming chart occurs in the finite catalogue.
-/

set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section

namespace ContinuousRectangleTilings

open scoped Classical

section

variable {nearFactor gap reach : ℕ} {P : Finset (Box 4)} {R : Box 4}
    {M base h0 A window N : ℕ}
    (F : RegulatedFaceFamily 4 nearFactor gap) (margin : ℕ)
    (hexcl : ∀ x phase, MarkedPlaneExclusion (MacroGridFaceMarked (F.boxAt x) R phase reach margin))
    (selected : WholeClassSelectorFamily P R M base h0 A window N)
    (hvalid : ∀ phase rank x p, WholeClassProfileSelectionValid F margin hexcl phase rank x p (selected phase rank x p))
    (x : FreeBinaryShift 4) (reference : Site 4)

theorem exists_incomingSelectedEdge_of_actual_label
    (phase : Offset R) (source : Site 4) (D : HalfOpenLatticeBox 4)
    (hD : D ∈ nearbyAssignedBoxes F x 5 reference) (hlower : D.lower = source)
    (label : ActualOwnerJointLabel F x R phase reach margin source)
    (data : WholeClassRunTuple P R M base h0 A window N)
    (hselected : selected (relativeRunPhase R phase source) (jointLabelRankCode label.val) x source = some data)
    (edge : ChosenDirectedRunEdge data)
    (hne : (data.route edge.axis edge.active).weight edge.fromIndex edge.toIndex ≠ 0) :
    ∃ r : IncomingSelectedRunEdgeIndex F margin hexcl selected hvalid x reference,
      (incomingSelectedRunEdge F margin hexcl selected hvalid x reference r).key =
        (source, relativeRunPhase R phase source, jointLabelRankCode label.val,
          chosenDirectedEdgeDescriptor data source edge) := by
  subst source
  have hd : selectedActualClassData F margin hexcl selected hvalid x phase D.lower label = data :=
    Option.some.inj ((actual_label_has_selected_whole_class F margin hexcl selected hvalid x phase D.lower label).choose_spec.1.symm.trans hselected)
  subst data
  exact ⟨⟨⟨phase, ⟨D, hD⟩, label⟩, ⟨edge, hne⟩⟩, rfl⟩

theorem mem_incomingSelectedRunEdgeCatalogue_iff (e : SelectedNonzeroRunEdgeIndex F selected x) :
    e ∈ incomingSelectedRunEdgeCatalogue F margin hexcl selected hvalid x reference ↔
      F.boxAt x e.source ∈ nearbyAssignedBoxes F x 5 reference := by
  constructor
  · intro he
    obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp he
    change F.boxAt x r.1.2.1.val.lower ∈ nearbyAssignedBoxes F x 5 reference
    rw [nearbyAssignedBoxes_lower_reference F x 5 reference r.1.2.1.property]
    exact r.1.2.1.property
  · intro hsource
    have hv := hvalid e.phase e.rank x e.source
    rw [e.selected_eq] at hv
    obtain ⟨phase, label, hp, hr, _⟩ := hv.1.1
    have hphase := hp.trans hv.2.1
    have hrank := hr.trans hv.2.2
    have hs : selected (relativeRunPhase R phase e.source) (jointLabelRankCode label.val) x e.source = some e.data := by
      rw [hphase, hrank]
      exact e.selected_eq
    obtain ⟨r, hkey⟩ := exists_incomingSelectedEdge_of_actual_label F margin hexcl selected hvalid x reference
      phase e.source (F.boxAt x e.source) hsource e.canonical label e.data hs e.edge e.nonzero
    rw [hphase, hrank] at hkey
    have he : incomingSelectedRunEdge F margin hexcl selected hvalid x reference r = e :=
      SelectedNonzeroRunEdgeIndex.key_injective hkey
    exact Finset.mem_image.mpr ⟨r, Finset.mem_univ _, he⟩

end

end ContinuousRectangleTilings
