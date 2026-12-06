import Theorems.RectangleTilingsRunRequestEdgeEquiv

/-!
# Exact finite incoming selected-edge catalogues

The actual finite source/class catalogue and the selected route's genuine
finite owner indices enumerate the nonzero directed edges without repeats.
The active-request equivalence reindexes their entire vector sum exactly.
-/

set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section

namespace ContinuousRectangleTilings

open scoped BigOperators Classical

def chosenRunEdgeFiniteCode {P : Finset (Box 4)} {R : Box 4} {M base h0 A window N : ℕ}
    (data : WholeClassRunTuple P R M base h0 A window N) (e : ChosenDirectedRunEdge data) :
    Fin 4 × Fin N × Fin N :=
  (e.axis, ⟨e.fromIndex.val, lt_of_lt_of_le e.fromIndex.isLt (data.route e.axis e.active).count_le⟩,
    ⟨e.toIndex.val, lt_of_lt_of_le e.toIndex.isLt (data.route e.axis e.active).count_le⟩)

theorem chosenRunEdgeFiniteCode_injective
    {P : Finset (Box 4)} {R : Box 4} {M base h0 A window N : ℕ}
    (data : WholeClassRunTuple P R M base h0 A window N) : Function.Injective (chosenRunEdgeFiniteCode data) := by
  rintro ⟨i, hi, D, E⟩ ⟨j, hj, D', E'⟩ he
  have hij : i = j := congrArg Prod.fst he
  subst j
  have hh : hi = hj := Subsingleton.elim _ _
  subst hj
  have hD : D = D' := Fin.ext (congrArg (fun k => k.2.1.val) he)
  have hE : E = E' := Fin.ext (congrArg (fun k => k.2.2.val) he)
  subst D'
  subst E'
  rfl

instance {P : Finset (Box 4)} {R : Box 4} {M base h0 A window N : ℕ}
    (data : WholeClassRunTuple P R M base h0 A window N) : Fintype (ChosenDirectedRunEdge data) :=
  Fintype.ofInjective (chosenRunEdgeFiniteCode data) (chosenRunEdgeFiniteCode_injective data)

abbrev NonzeroChosenRunEdge {P : Finset (Box 4)} {R : Box 4} {M base h0 A window N : ℕ}
    (data : WholeClassRunTuple P R M base h0 A window N) :=
  { e : ChosenDirectedRunEdge data // (data.route e.axis e.active).weight e.fromIndex e.toIndex ≠ 0 }

section

variable {nearFactor gap reach : ℕ} {P : Finset (Box 4)} {R : Box 4} {M base h0 A window N : ℕ}
    (F : RegulatedFaceFamily 4 nearFactor gap) (margin : ℕ)
    (hexcl : ∀ x phase, MarkedPlaneExclusion (MacroGridFaceMarked (F.boxAt x) R phase reach margin))
    (selected : WholeClassSelectorFamily P R M base h0 A window N)
    (hvalid : ∀ phase rank x p, WholeClassProfileSelectionValid F margin hexcl phase rank x p (selected phase rank x p))
    (x : FreeBinaryShift 4) (reference : Site 4)

abbrev IncomingSelectedRunEdgeIndex :=
  Σ cls : IncomingSelectedClassIndex (R := R) (reach := reach) F margin x reference,
    NonzeroChosenRunEdge (selectedActualClassData F margin hexcl selected hvalid x cls.1 cls.2.1.val.lower cls.2.2)

def incomingSelectedRunEdge (r : IncomingSelectedRunEdgeIndex F margin hexcl selected hvalid x reference) :
    SelectedNonzeroRunEdgeIndex F selected x := by
  have href := nearbyAssignedBoxes_lower_reference F x 5 reference r.1.2.1.property
  have hs := (actual_label_has_selected_whole_class F margin hexcl selected hvalid x r.1.1 r.1.2.1.val.lower r.1.2.2).choose_spec
  exact ⟨r.1.2.1.val.lower, relativeRunPhase R r.1.1 r.1.2.1.val.lower, jointLabelRankCode r.1.2.2.val,
    selectedActualClassData F margin hexcl selected hvalid x r.1.1 r.1.2.1.val.lower r.1.2.2,
    congrArg HalfOpenLatticeBox.lower href, hs.1, r.2.val, r.2.property⟩

theorem incomingSelectedRunEdge_injective :
    Function.Injective (incomingSelectedRunEdge F margin hexcl selected hvalid x reference) := by
  intro r s he
  have hclass : incomingSelectedClass F margin hexcl selected hvalid x reference r.1 =
      incomingSelectedClass F margin hexcl selected hvalid x reference s.1 := by
    apply Subtype.ext
    exact Prod.ext (congrArg SelectedNonzeroRunEdgeIndex.source he)
      (Prod.ext (congrArg SelectedNonzeroRunEdgeIndex.phase he) (congrArg SelectedNonzeroRunEdgeIndex.rank he))
  have hcls := incomingSelectedClass_injective F margin hexcl selected hvalid x reference hclass
  rcases r with ⟨cls, e⟩
  rcases s with ⟨cls', e'⟩
  have hc : cls = cls' := hcls
  subst cls'
  have hee : e = e' := by
    apply Subtype.ext
    apply chosenDirectedEdgeDescriptor_injective _ cls.2.1.val.lower
    exact congrArg (fun t : SelectedNonzeroRunEdgeIndex F selected x =>
      chosenDirectedEdgeDescriptor t.data t.source t.edge) he
  subst e'
  rfl

def incomingSelectedRunEdgeCatalogue : Finset (SelectedNonzeroRunEdgeIndex F selected x) :=
  Finset.univ.image (incomingSelectedRunEdge F margin hexcl selected hvalid x reference)

theorem sum_incomingSelectedRunEdgeCatalogue {G : Type*} [AddCommMonoid G]
    (f : SelectedNonzeroRunEdgeIndex F selected x → G) :
    (∑ e ∈ incomingSelectedRunEdgeCatalogue F margin hexcl selected hvalid x reference, f e) =
      ∑ r : IncomingSelectedRunEdgeIndex F margin hexcl selected hvalid x reference,
        f (incomingSelectedRunEdge F margin hexcl selected hvalid x reference r) := by
  unfold incomingSelectedRunEdgeCatalogue
  rw [Finset.sum_image (fun r _ s _ he => incomingSelectedRunEdge_injective F margin hexcl selected hvalid x reference he)]

def incomingOriginalRunRequestCatalogue {meshBound : ℕ}
    (hmesh : ∀ j, (R j : ℕ) ≤ meshBound) (hreach : 2 * meshBound ≤ reach)
    (hscale : ∀ j, (R j : ℕ) ≤ F.scale) :
    Finset (ChosenOriginalRunRequestIndex (reach := reach) F margin selected x) :=
  (incomingSelectedRunEdgeCatalogue F margin hexcl selected hvalid x reference).map
    (runRequestEquivSelectedNonzeroEdge F margin selected x hexcl hmesh hreach hscale hvalid).symm.toEmbedding

theorem sum_incomingOriginalRunRequestCatalogue {G : Type*} [AddCommMonoid G] {meshBound : ℕ}
    (hmesh : ∀ j, (R j : ℕ) ≤ meshBound) (hreach : 2 * meshBound ≤ reach)
    (hscale : ∀ j, (R j : ℕ) ≤ F.scale) (f : SelectedNonzeroRunEdgeIndex F selected x → G) :
    (∑ r ∈ incomingOriginalRunRequestCatalogue F margin hexcl selected hvalid x reference hmesh hreach hscale,
      f (runRequestEquivSelectedNonzeroEdge F margin selected x hexcl hmesh hreach hscale hvalid r)) =
      ∑ r : IncomingSelectedRunEdgeIndex F margin hexcl selected hvalid x reference,
        f (incomingSelectedRunEdge F margin hexcl selected hvalid x reference r) := by
  unfold incomingOriginalRunRequestCatalogue
  rw [Finset.sum_map]
  simp only [Equiv.toEmbedding_apply, Equiv.apply_symm_apply]
  exact sum_incomingSelectedRunEdgeCatalogue F margin hexcl selected hvalid x reference f

end

end ContinuousRectangleTilings
