import Theorems.RectangleTilingsProtectedFamilyRequestColors

/-!
# A selected class has exactly one actual compact request

Canonical candidate decoding is injective.  The selected compact filter
therefore has no duplicate for a fixed physical macro source, source-relative
phase and joint class rank, including across different request anchors.
-/

set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section

namespace ContinuousRectangleTilings

open scoped Classical

theorem boxOfEndpointPair_injective : Function.Injective boxOfEndpointPair := by
  intro a b he
  exact Prod.ext (congrArg HalfOpenLatticeBox.lower he) (congrArg HalfOpenLatticeBox.upper he)

theorem runCandidateCoordinatesOfDescriptor_injective (R : Box 4) :
    Function.Injective (runCandidateCoordinatesOfDescriptor R) := by
  intro a b he
  apply Prod.ext (congrArg RunCandidateCoordinates.phase he)
  apply Prod.ext (boxOfEndpointPair_injective (congrArg RunCandidateCoordinates.source he))
  apply Prod.ext (congrArg RunCandidateCoordinates.rank he)
  apply Prod.ext (boxOfEndpointPair_injective (congrArg RunCandidateCoordinates.fromOwner he))
  exact Prod.ext (congrArg RunCandidateCoordinates.kind he)
    (boxOfEndpointPair_injective (congrArg RunCandidateCoordinates.toOwner he))

theorem actualIncomingRunCoordinates_of_descriptor {nearFactor gap reach : ℕ}
    (F : RegulatedFaceFamily 4 nearFactor gap) (x : FreeBinaryShift 4) (R : Box 4)
    (margin : ℕ) (anchor : Site 4) (label : AllPhaseIncomingRunLabel F x R reach margin anchor) :
    runCandidateCoordinatesOfDescriptor R (allPhaseIncomingRunDescriptor F x R reach margin anchor label) =
      actualIncomingRunCoordinates F x R margin anchor label := by
  unfold runCandidateCoordinatesOfDescriptor allPhaseIncomingRunDescriptor incomingRunRelativeDescriptor actualIncomingRunCoordinates
  simp only [boxOfEndpointPair_relativeBoxEndpoints, jointLabelRankCode]

theorem actual_candidate_codes_eq_of_coordinates {nearFactor gap reach : ℕ}
    (F : RegulatedFaceFamily 4 nearFactor gap) (x : FreeBinaryShift 4) (R : Box 4)
    (margin : ℕ) (anchor : Site 4) {a b : ℕ}
    (ha : a ∈ actualRunCandidateCodes F R reach margin x anchor)
    (hb : b ∈ actualRunCandidateCodes F R reach margin x anchor)
    {c e : RunCandidateCoordinates R}
    (hca : decodeRunCandidateCoordinates R a = some c)
    (hcb : decodeRunCandidateCoordinates R b = some e) (hce : c = e) : a = b := by
  obtain ⟨la, hea, hda⟩ := actual_candidate_code_readback F x R margin anchor ha
  obtain ⟨lb, heb, hdb⟩ := actual_candidate_code_readback F x R margin anchor hb
  have hcoord : actualIncomingRunCoordinates F x R margin anchor la =
      actualIncomingRunCoordinates F x R margin anchor lb :=
    (Option.some.inj (hda.symm.trans hca)).trans (hce.trans (Option.some.inj (hcb.symm.trans hdb)))
  have hd : allPhaseIncomingRunDescriptor F x R reach margin anchor la =
      allPhaseIncomingRunDescriptor F x R reach margin anchor lb := by
    apply runCandidateCoordinatesOfDescriptor_injective R
    rw [actualIncomingRunCoordinates_of_descriptor, actualIncomingRunCoordinates_of_descriptor]
    exact hcoord
  exact hea.symm.trans ((congrArg Encodable.encode hd).trans heb)

theorem runCandidateCoordinates_eq {R : Box 4} {c e : RunCandidateCoordinates R}
    (hp : c.phase = e.phase) (hs : c.source = e.source) (hr : c.rank = e.rank)
    (hf : c.fromOwner = e.fromOwner) (hk : c.kind = e.kind) (ht : c.toOwner = e.toOwner) : c = e := by
  cases c
  cases e
  cases hp
  cases hs
  cases hr
  cases hf
  cases hk
  cases ht
  rfl

/-- Physical class provenance fixes the actual request anchor and code.
No choice of compact reduction or packet tiling has entered this identity. -/
theorem chosen_compact_request_unique_of_class
    {nearFactor gap reach : ℕ} {P : Finset (Box 4)} {R : Box 4} {M base h0 A window N : ℕ}
    (F : RegulatedFaceFamily 4 nearFactor gap) (x : FreeBinaryShift 4) (margin : ℕ)
    (selected : WholeClassSelectorFamily P R M base h0 A window N)
    {p q : Site 4} {a b : ℕ}
    (ha : a ∈ chosenCompactCoreRequests (reach := reach) F margin selected x p)
    (hb : b ∈ chosenCompactCoreRequests (reach := reach) F margin selected x q)
    {c e : RunCandidateCoordinates R}
    (hca : decodeRunCandidateCoordinates R a = some c)
    (hcb : decodeRunCandidateCoordinates R b = some e)
    (hsource : p + c.source.lower = q + e.source.lower)
    (hphase : c.sourcePhase = e.sourcePhase) (hrank : c.rank = e.rank) : p = q ∧ a = b := by
  obtain ⟨hacan, ca, hca', hcorea⟩ := (mem_chosenCompactCoreRequests_iff F margin selected x p a).mp ha
  obtain ⟨hbcan, eb, hcb', hcoreb⟩ := (mem_chosenCompactCoreRequests_iff F margin selected x q b).mp hb
  have hcae : ca = c := Option.some.inj (hca'.symm.trans hca)
  have hcbe : eb = e := Option.some.inj (hcb'.symm.trans hcb)
  subst ca
  subst eb
  cases hsel : selected c.sourcePhase c.rank x (p + c.source.lower) with
  | none => simp only [hsel, RunCandidateCoordinates.IsChosenCompactCore] at hcorea
  | some data =>
    have hselb : selected e.sourcePhase e.rank x (q + e.source.lower) = some data := by
      rw [← hphase, ← hrank, ← hsource]
      exact hsel
    rw [hsel] at hcorea
    rw [hselb] at hcoreb
    have hownera := chosen_compact_core_owner_readback F x margin p (data := data) hacan hca hcorea
    have hownerb := chosen_compact_core_owner_readback F x margin q (data := data) hbcan hcb hcoreb
    have hpq : p = q := by
      have hlowa := hownera.2
      rw [hsource] at hlowa
      exact hlowa.symm.trans hownerb.2
    subst q
    refine ⟨rfl, ?_⟩
    have hlower : c.source.lower = e.source.lower := add_left_cancel hsource
    have hsrca := (decoded_candidate_source_is_canonical F x R margin p hacan hca).2
    have hsrcb := (decoded_candidate_source_is_canonical F x R margin p hbcan hcb).2
    have hsrc : c.source = e.source := by rw [hsrca, hsrcb, hlower]
    have hph : c.phase = e.phase := by
      apply relativeRunPhase_injective R c.source.lower
      change c.sourcePhase = relativeRunPhase R e.phase c.source.lower
      rw [hlower]
      exact hphase
    have hfrom : c.fromOwner = e.fromOwner := by
      apply HalfOpenLatticeBox.translate_injective p
      calc
        c.fromOwner.translate p = F.boxAt x (p + c.source.lower + data.family.origin) := hownera.1.symm
        _ = F.boxAt x (p + e.source.lower + data.family.origin) := by rw [hlower]
        _ = e.fromOwner.translate p := hownerb.1
    have hkind : c.kind = e.kind := hcorea.2.2.1.trans hcoreb.2.2.1.symm
    have hto : c.toOwner = e.toOwner :=
      hcorea.2.2.2.1.symm.trans (hfrom.trans hcoreb.2.2.2.1)
    exact actual_candidate_codes_eq_of_coordinates F x R margin p hacan hbcan hca hcb
      (runCandidateCoordinates_eq hph hsrc hrank hfrom hkind hto)

end ContinuousRectangleTilings
