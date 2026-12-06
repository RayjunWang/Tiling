import Theorems.RectangleTilingsTaggedRunOverlay

/-!
# Descriptor readback and completeness of the actual active edge field

Candidate decoding recovers literal relative boxes and the source phase.
Every nonzero selected route edge has an oriented negative owner and
appears in the active field at that owner's canonical lower corner.
-/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

open scoped BigOperators Topology Classical

theorem boxOfEndpointPair_relativeBoxEndpoints (B : HalfOpenLatticeBox 4) (anchor : Site 4) :
    boxOfEndpointPair (relativeBoxEndpoints anchor B)=B.translate (-anchor) := by
  apply HalfOpenLatticeBox.ext <;> funext j
  all_goals simp only [boxOfEndpointPair, relativeBoxEndpoints, HalfOpenLatticeBox.translate, Pi.add_apply, Pi.sub_apply, Pi.neg_apply]; omega

def actualIncomingRunCoordinates {nearFactor gap reach : ℕ}
    (F : RegulatedFaceFamily 4 nearFactor gap) (x : FreeBinaryShift 4) (R : Box 4) (margin : ℕ) (anchor : Site 4)
    (label : AllPhaseIncomingRunLabel F x R reach margin anchor) : RunCandidateCoordinates R :=
  ⟨relativeRunPhase R label.1 anchor, label.2.1.1.val.translate (-anchor), jointLabelRankCode label.2.1.2.1.val,
    label.2.1.2.2.1.val.translate (-anchor), label.2.1.2.2.2, label.2.2.val.translate (-anchor)⟩

theorem decode_actual_incoming_run_code {nearFactor gap reach : ℕ}
    (F : RegulatedFaceFamily 4 nearFactor gap) (x : FreeBinaryShift 4) (R : Box 4) (margin : ℕ) (anchor : Site 4)
    (label : AllPhaseIncomingRunLabel F x R reach margin anchor) :
    decodeRunCandidateCoordinates R (allPhaseIncomingRunCode F x R reach margin anchor label)=
      some (actualIncomingRunCoordinates F x R margin anchor label) := by
  unfold decodeRunCandidateCoordinates allPhaseIncomingRunCode
  rw [Encodable.encodek]
  simp only [Option.map_some]
  unfold runCandidateCoordinatesOfDescriptor allPhaseIncomingRunDescriptor incomingRunRelativeDescriptor actualIncomingRunCoordinates
  simp only [boxOfEndpointPair_relativeBoxEndpoints, jointLabelRankCode]

theorem relativeRunPhase_rebase (R : Box 4) (phase : Offset R) (anchor source : Site 4) :
    relativeRunPhase R (relativeRunPhase R phase anchor) (source-anchor)=relativeRunPhase R phase source := by
  have h := relativeRunPhase_translate R (-anchor) source phase
  simpa only [translateRunPhase, neg_neg, show -anchor+source=source-anchor by abel] using h

theorem actualIncomingRunCoordinates_sourcePhase {nearFactor gap reach : ℕ}
    (F : RegulatedFaceFamily 4 nearFactor gap) (x : FreeBinaryShift 4) (R : Box 4) (margin : ℕ) (anchor : Site 4)
    (label : AllPhaseIncomingRunLabel F x R reach margin anchor) :
    (actualIncomingRunCoordinates F x R margin anchor label).sourcePhase=
      relativeRunPhase R label.1 label.2.1.1.val.lower := by
  change relativeRunPhase R (relativeRunPhase R label.1 anchor) (-anchor+label.2.1.1.val.lower)=_
  rw [show -anchor+label.2.1.1.val.lower=label.2.1.1.val.lower-anchor by abel]
  exact relativeRunPhase_rebase R label.1 anchor label.2.1.1.val.lower

theorem negativeOwnerAtZero_of_left_face {i j : Fin 4} {D E : HalfOpenLatticeBox 4}
    (hji : j ≠ i) (hface : D.upper j=E.lower j)
    (htangent : ∀ k ≠ j, max (D.lower k) (E.lower k) < min (D.upper k) (E.upper k)) :
    NegativeOwnerAtZero i (D.translate (-D.lower)) (E.translate (-D.lower)) := by
  refine ⟨j, hji, ?_, Or.inl ⟨?_, ?_⟩⟩
  · intro k hkj
    have h := htangent k hkj
    simp only [HalfOpenLatticeBox.translate, Pi.add_apply, Pi.neg_apply]
    omega
  · simpa only [HalfOpenLatticeBox.translate, Pi.add_apply, add_right_inj] using hface
  · exact neg_add_cancel _

theorem negativeOwnerAtZero_of_right_face {i j : Fin 4} {D E : HalfOpenLatticeBox 4}
    (hji : j ≠ i) (hface : E.upper j=D.lower j)
    (htangent : ∀ k ≠ j, max (D.lower k) (E.lower k) < min (D.upper k) (E.upper k)) :
    NegativeOwnerAtZero i (D.translate (-E.lower)) (E.translate (-E.lower)) := by
  refine ⟨j, hji, ?_, Or.inr ⟨?_, ?_⟩⟩
  · intro k hkj
    have h := htangent k hkj
    simp only [HalfOpenLatticeBox.translate, Pi.add_apply, Pi.neg_apply]
    omega
  · simpa only [HalfOpenLatticeBox.translate, Pi.add_apply, add_right_inj] using hface
  · exact neg_add_cancel _

theorem WholeClassRunTuple.exists_negative_owner_target
    {nearFactor gap reach : ℕ} {P : Finset (Box 4)} {R : Box 4} {M base h0 A window N : ℕ}
    (data : WholeClassRunTuple P R M base h0 A window N) (F : RegulatedFaceFamily 4 nearFactor gap) (margin : ℕ)
    (hexcl : ∀ x phase, MarkedPlaneExclusion (MacroGridFaceMarked (F.boxAt x) R phase reach margin))
    (x : FreeBinaryShift 4) (source : Site 4) (hreal : data.IsRealized F margin hexcl x source)
    (i : Fin 4) (hi : data.template.tails i ≠ 0) (D E : Fin (data.route i hi).count)
    (hne : (data.route i hi).weight D E ≠ 0) :
    ∃ target : Fin (data.route i hi).count, (target=D ∨ target=E) ∧
      NegativeOwnerAtZero i
        ((((data.route i hi).owner D).translate source).translate (-(((data.route i hi).owner target).translate source).lower))
        ((((data.route i hi).owner E).translate source).translate (-(((data.route i hi).owner target).translate source).lower)) := by
  let routing := (data.route i hi).routing F x source (hreal.2 i hi)
  have hnonzero : routing.weight D E ≠ 0 := by
    rw [(data.route i hi).routing_weight]
    intro he
    apply hne
    apply chargeShift_injective (deleteAxisPalette P i) (Fin.removeNth i source)
    exact he.trans (map_zero _).symm
  obtain ⟨j, hji, hface, htangent⟩ := routing.transverse D E hnonzero
  rcases hface with hface | hface
  · exact ⟨D, Or.inl rfl, negativeOwnerAtZero_of_left_face hji hface htangent⟩
  · exact ⟨E, Or.inr rfl, negativeOwnerAtZero_of_right_face hji hface htangent⟩

theorem WholeClassRunTuple.edge_active_at_negative_target
    {nearFactor gap meshBound reach : ℕ} {P : Finset (Box 4)} {R : Box 4} {M base h0 A window N : ℕ}
    (data : WholeClassRunTuple P R M base h0 A window N) (F : RegulatedFaceFamily 4 nearFactor gap) (margin : ℕ)
    (hexcl : ∀ x phase, MarkedPlaneExclusion (MacroGridFaceMarked (F.boxAt x) R phase reach margin))
    (hmesh : ∀ j, (R j : ℕ) ≤ meshBound) (hreach : 2*meshBound ≤ reach) (hscale : ∀ j, (R j : ℕ) ≤ F.scale)
    (selected : WholeClassSelectorFamily P R M base h0 A window N)
    (x : FreeBinaryShift 4) (source : Site 4) (hcanonical : (F.boxAt x source).lower=source)
    (hreal : data.IsRealized F margin hexcl x source) (hselected : selected data.phase data.rank x source=some data)
    (i : Fin 4) (hi : data.template.tails i ≠ 0) (D E target : Fin (data.route i hi).count)
    (hne : (data.route i hi).weight D E ≠ 0)
    (hnegative : NegativeOwnerAtZero i
      ((((data.route i hi).owner D).translate source).translate (-(((data.route i hi).owner target).translate source).lower))
      ((((data.route i hi).owner E).translate source).translate (-(((data.route i hi).owner target).translate source).lower))) :
    let anchor := (((data.route i hi).owner target).translate source).lower
    ∃ code ∈ chosenActiveRunRequests (reach:=reach) F margin selected x anchor,
    ∃ c : RunCandidateCoordinates R, decodeRunCandidateCoordinates R code=some c ∧
      c.source.lower=source-anchor ∧ c.sourcePhase=data.phase ∧ c.rank=data.rank ∧ c.kind=i.succ ∧
      c.fromOwner=(((data.route i hi).owner D).translate source).translate (-anchor) ∧
      c.toOwner=(((data.route i hi).owner E).translate source).translate (-anchor) := by
  let anchor := (((data.route i hi).owner target).translate source).lower
  obtain ⟨phase, encode, hphase, hencode⟩ := data.exists_actual_incoming_edge_encoding F margin hexcl hmesh hreach hscale
    x source hcanonical hreal i hi target
  have hattrs := hencode (D,E)
  let label : AllPhaseIncomingRunLabel F x R reach margin anchor := ⟨phase, encode (D,E)⟩
  let c := actualIncomingRunCoordinates F x R margin anchor label
  let code := allPhaseIncomingRunCode F x R reach margin anchor label
  have hsource : c.source.lower=source-anchor := by
    change -anchor+(encode (D,E)).1.1.val.lower=source-anchor
    rw [hattrs.1, hcanonical]
    abel
  have hsourceAnchor : anchor+c.source.lower=source := by rw [hsource]; abel
  have hprofile : c.sourcePhase=data.phase := by
    rw [actualIncomingRunCoordinates_sourcePhase]
    change relativeRunPhase R phase (encode (D,E)).1.1.val.lower=data.phase
    rw [hattrs.1, hcanonical]
    exact hphase
  have hrank : c.rank=data.rank := hattrs.2.1
  have hkind : c.kind=i.succ := hattrs.2.2.2.1
  have hfrom : c.fromOwner=(((data.route i hi).owner D).translate source).translate (-anchor) := by
    change (encode (D,E)).1.2.2.1.val.translate (-anchor)=_
    rw [hattrs.2.2.1]
  have hto : c.toOwner=(((data.route i hi).owner E).translate source).translate (-anchor) := by
    change (encode (D,E)).2.val.translate (-anchor)=_
    rw [hattrs.2.2.2.2.1]
  have hchosen : selected c.sourcePhase c.rank x (anchor+c.source.lower)=some data := by
    rw [hprofile, hrank, hsourceAnchor]
    exact hselected
  have hactive : c.IsChosenActiveEdge (some data) := by
    refine ⟨hprofile.symm, hrank.symm, i, hi, D, E, hkind, ?_, ?_, hne, ?_⟩
    · rw [hfrom, hsource, HalfOpenLatticeBox.translate_add]
      congr 1
      abel
    · rw [hto, hsource, HalfOpenLatticeBox.translate_add]
      congr 1
      abel
    · rw [hfrom, hto]
      exact hnegative
  have hmem : code ∈ chosenActiveRunRequests (reach:=reach) F margin selected x anchor := by
    apply (mem_chosenActiveRunRequests_iff F margin selected x anchor code).mpr
    refine ⟨hattrs.2.2.2.2.2, c, decode_actual_incoming_run_code F x R margin anchor label, ?_⟩
    rw [hchosen]
    exact hactive
  exact ⟨code, hmem, c, decode_actual_incoming_run_code F x R margin anchor label, hsource, hprofile, hrank, hkind, hfrom, hto⟩

/-- Completeness of the actual active request field: every nonzero chosen
directed edge has a code at its real oriented negative-owner anchor,
retaining the source, phase, joint class, axis and both owner slots. -/
theorem WholeClassRunTuple.nonzero_edge_has_active_request
    {nearFactor gap meshBound reach : ℕ} {P : Finset (Box 4)} {R : Box 4} {M base h0 A window N : ℕ}
    (data : WholeClassRunTuple P R M base h0 A window N) (F : RegulatedFaceFamily 4 nearFactor gap) (margin : ℕ)
    (hexcl : ∀ x phase, MarkedPlaneExclusion (MacroGridFaceMarked (F.boxAt x) R phase reach margin))
    (hmesh : ∀ j, (R j : ℕ) ≤ meshBound) (hreach : 2*meshBound ≤ reach) (hscale : ∀ j, (R j : ℕ) ≤ F.scale)
    (selected : WholeClassSelectorFamily P R M base h0 A window N)
    (x : FreeBinaryShift 4) (source : Site 4) (hcanonical : (F.boxAt x source).lower=source)
    (hreal : data.IsRealized F margin hexcl x source) (hselected : selected data.phase data.rank x source=some data)
    (i : Fin 4) (hi : data.template.tails i ≠ 0) (D E : Fin (data.route i hi).count)
    (hne : (data.route i hi).weight D E ≠ 0) :
    ∃ target : Fin (data.route i hi).count, (target=D ∨ target=E) ∧
      let anchor := (((data.route i hi).owner target).translate source).lower
      ∃ code ∈ chosenActiveRunRequests (reach:=reach) F margin selected x anchor,
      ∃ c : RunCandidateCoordinates R, decodeRunCandidateCoordinates R code=some c ∧
        c.source.lower=source-anchor ∧ c.sourcePhase=data.phase ∧ c.rank=data.rank ∧ c.kind=i.succ ∧
        c.fromOwner=(((data.route i hi).owner D).translate source).translate (-anchor) ∧
        c.toOwner=(((data.route i hi).owner E).translate source).translate (-anchor) := by
  obtain ⟨target, htarget, hnegative⟩ := data.exists_negative_owner_target F margin hexcl x source hreal i hi D E hne
  exact ⟨target, htarget, data.edge_active_at_negative_target F margin hexcl hmesh hreach hscale selected x source
    hcanonical hreal hselected i hi D E target hne hnegative⟩

end ContinuousRectangleTilings
