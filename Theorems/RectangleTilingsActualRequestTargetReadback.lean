import Theorems.RectangleTilingsActualIncomingEdgeCompleteness

/-!
# Actual request vectors equal their source-relative targets

Both request equivalences preserve the literal signed physical vector.
The exact relative target therefore returns that vector after translating
back from the real request anchor.
-/

set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section

namespace ContinuousRectangleTilings

open scoped BigOperators Classical

section

variable {nearFactor gap reach : ℕ} {P : Finset (Box 4)} {R : Box 4} {M base h0 A window N : ℕ}
    (F : RegulatedFaceFamily 4 nearFactor gap) (margin : ℕ)
    (selected : WholeClassSelectorFamily P R M base h0 A window N) (x : FreeBinaryShift 4)

theorem compact_request_vector_eq_target (negative : Bool)
    (r : ChosenCompactRequestIndex (reach := reach) F margin selected x) (H : HalfOpenLatticeBox 4) :
    (compactRequestSelectedClass (reach := reach) F margin selected x r).coreVector negative H =
      chargeShift P r.1 (compactCodeTarget F selected negative x r.1 r.2.val (H.translate (-r.1))) := by
  let c := chosenCompactCoordinates (reach := reach) F margin selected x r
  let cls := compactRequestSelectedClass (reach := reach) F margin selected x r
  have hc := chosenCompactCoordinates_spec (reach := reach) F margin selected x r
  have hs : selected c.sourcePhase c.rank x (r.1 + c.source.lower) = some cls.data := cls.selected_eq
  have hcore : c.IsChosenCompactCore (some cls.data) := by
    have h := hc.2
    rw [hs] at h
    exact h
  have h := normalized_actual_core_eq_compactCodeTarget F selected negative x r.1 r.2.val c cls.data hc.1 hs hcore (H.translate (-r.1))
  simp only [HalfOpenLatticeBox.translate_add, add_neg_cancel, HalfOpenLatticeBox.translate_zero] at h
  have ht := congrArg (chargeShift P r.1) h
  rw [chargeShift_add, add_neg_cancel, chargeShift_zero] at ht
  exact ht

theorem RunCandidateCoordinates.matches_selected_edge_of_descriptor
    (c : RunCandidateCoordinates R) (data : WholeClassRunTuple P R M base h0 A window N)
    (hactive : c.IsChosenActiveEdge (some data)) (e : ChosenDirectedRunEdge data)
    (p : Site 4) (hk : c.kind = e.axis.succ)
    (hf : ((data.route e.axis e.active).owner e.fromIndex).translate (p + c.source.lower) = c.fromOwner.translate p)
    (ht : ((data.route e.axis e.active).owner e.toIndex).translate (p + c.source.lower) = c.toOwner.translate p)
    (hn : (data.route e.axis e.active).weight e.fromIndex e.toIndex ≠ 0) :
    c.MatchesSelectedEdge data e := by
  refine ⟨hk, ?_, ?_, hn, ?_⟩
  · apply HalfOpenLatticeBox.translate_injective p
    change (((data.route e.axis e.active).owner e.fromIndex).translate c.source.lower).translate p = c.fromOwner.translate p
    rw [HalfOpenLatticeBox.translate_add]
    exact hf
  · apply HalfOpenLatticeBox.translate_injective p
    change (((data.route e.axis e.active).owner e.toIndex).translate c.source.lower).translate p = c.toOwner.translate p
    rw [HalfOpenLatticeBox.translate_add]
    exact ht
  · obtain ⟨_, _, i, _, _, _, hki, _, _, _, hneg⟩ := hactive
    have hi : i = e.axis := by
      apply Fin.ext
      have he := congrArg Fin.val (hki.symm.trans hk)
      change i.val + 1 = e.axis.val + 1 at he
      omega
    simpa only [hi] using hneg

theorem run_request_equiv_represents {meshBound : ℕ}
    (hexcl : ∀ x phase, MarkedPlaneExclusion (MacroGridFaceMarked (F.boxAt x) R phase reach margin))
    (hmesh : ∀ j, (R j : ℕ) ≤ meshBound) (hreach : 2 * meshBound ≤ reach)
    (hscale : ∀ j, (R j : ℕ) ≤ F.scale)
    (hvalid : ∀ phase rank x p, WholeClassProfileSelectionValid F margin hexcl phase rank x p (selected phase rank x p))
    (r : ChosenOriginalRunRequestIndex (reach := reach) F margin selected x) :
    ActiveRunRequestRepresentsEdge F margin selected x r
      (runRequestEquivSelectedNonzeroEdge F margin selected x hexcl hmesh hreach hscale hvalid r) :=
  (activeRequest_has_selected_nonzero_edge F margin selected x hexcl hvalid r).choose_spec

theorem original_request_vector_eq_target {meshBound : ℕ}
    (hexcl : ∀ x phase, MarkedPlaneExclusion (MacroGridFaceMarked (F.boxAt x) R phase reach margin))
    (hmesh : ∀ j, (R j : ℕ) ≤ meshBound) (hreach : 2 * meshBound ≤ reach)
    (hscale : ∀ j, (R j : ℕ) ≤ F.scale)
    (hvalid : ∀ phase rank x p, WholeClassProfileSelectionValid F margin hexcl phase rank x p (selected phase rank x p))
    (hM : ∀ C ∈ P, ∀ j : Fin 4, (C j : ℕ) ∣ M) (negative : Bool)
    (r : ChosenOriginalRunRequestIndex (reach := reach) F margin selected x) (H : HalfOpenLatticeBox 4) :
    (runRequestEquivSelectedNonzeroEdge F margin selected x hexcl hmesh hreach hscale hvalid r).ownerVector hM negative H =
      chargeShift P r.1 (originalRunCodeTarget selected hM negative x r.1 r.2.val (H.translate (-r.1))) := by
  let e := runRequestEquivSelectedNonzeroEdge F margin selected x hexcl hmesh hreach hscale hvalid r
  obtain ⟨c, hd, hsource, hphase, hrank, hdesc⟩ :=
    run_request_equiv_represents F margin selected x hexcl hmesh hreach hscale hvalid r
  have hs : selected c.sourcePhase c.rank x (r.1 + c.source.lower) = some e.data := by
    rw [← hsource, ← hphase, ← hrank]
    exact e.selected_eq
  have hactive : c.IsChosenActiveEdge (some e.data) := by
    obtain ⟨_, c', hd', ha⟩ := (mem_chosenActiveRunRequests_iff F margin selected x r.1 r.2.val).mp r.2.property
    have hec : c' = c := Option.some.inj (hd'.symm.trans hd)
    subst c'
    rw [hs] at ha
    exact ha
  have hreal : e.data.IsRealized F margin hexcl x (r.1 + c.source.lower) := by
    have hv := hvalid e.phase e.rank x e.source
    rw [e.selected_eq] at hv
    rw [← hsource]
    exact hv.1
  have hmatch : c.MatchesSelectedEdge e.data e.edge := by
    apply c.matches_selected_edge_of_descriptor e.data hactive e.edge r.1
    · exact (congrArg Prod.fst hdesc).symm
    · rw [← hsource]
      exact congrArg (fun k => k.2.1) hdesc
    · rw [← hsource]
      exact congrArg (fun k => k.2.2) hdesc
    · exact e.nonzero
  have hn := normalized_actual_edge_eq_relativeOriginalRunTarget F margin hexcl hM negative x r.1 c e.data
    hreal hactive e.edge hmatch (H.translate (-r.1))
  dsimp only at hn
  rw [RelativeRunRouting.routing_weight] at hn
  simp only [HalfOpenLatticeBox.translate_add, add_neg_cancel, HalfOpenLatticeBox.translate_zero] at hn
  have ht := congrArg (chargeShift P r.1) hn
  rw [chargeShift_add, add_neg_cancel, chargeShift_zero] at ht
  simp only [originalRunCodeTarget, hd, hs]
  rw [← ht]
  unfold SelectedNonzeroRunEdgeIndex.ownerVector WholeClassRunTuple.physicalEdgeVector
  rw [hsource]

end

end ContinuousRectangleTilings
