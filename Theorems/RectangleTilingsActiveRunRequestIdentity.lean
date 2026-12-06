import Theorems.RectangleTilingsChosenActiveRequestCompleteness

/-!
# Actual source readback and uniqueness of oriented request anchors

Decoding a genuine candidate recovers its actual canonical macro source.
A transverse face between positive boxes determines one negative-owner
anchor, preventing duplicate requests for the same directed chosen edge.
-/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

open scoped BigOperators Topology Classical

def OrderedTransverseFace (i : Fin 4) (D E : HalfOpenLatticeBox 4) : Prop :=
  ∃ j : Fin 4, j ≠ i ∧ D.upper j=E.lower j ∧
    ∀ k ≠ j, max (D.lower k) (E.lower k) < min (D.upper k) (E.upper k)

theorem NegativeOwnerAtZero.anchor_cases {i : Fin 4} {D E : HalfOpenLatticeBox 4} (anchor : Site 4)
    (h : NegativeOwnerAtZero i (D.translate (-anchor)) (E.translate (-anchor))) :
    (anchor=D.lower ∧ OrderedTransverseFace i D E) ∨ (anchor=E.lower ∧ OrderedTransverseFace i E D) := by
  obtain ⟨j, hji, htangent, hface⟩ := h
  have htan (k : Fin 4) (hkj : k ≠ j) : max (D.lower k) (E.lower k) < min (D.upper k) (E.upper k) := by
    have h := htangent k hkj
    simp only [HalfOpenLatticeBox.translate, Pi.add_apply, Pi.neg_apply] at h
    omega
  rcases hface with ⟨hface, hlow⟩ | ⟨hface, hlow⟩
  · left
    refine ⟨?_, j, hji, ?_, htan⟩
    · funext k
      have h := congrFun hlow k
      change -anchor k+D.lower k=0 at h
      omega
    · simp only [HalfOpenLatticeBox.translate, Pi.add_apply, add_right_inj] at hface
      exact hface
  · right
    refine ⟨?_, j, hji, ?_, ?_⟩
    · funext k
      have h := congrFun hlow k
      change -anchor k+E.lower k=0 at h
      omega
    · simp only [HalfOpenLatticeBox.translate, Pi.add_apply, add_right_inj] at hface
      exact hface
    · intro k hkj
      simpa only [max_comm, min_comm] using htan k hkj

theorem orderedTransverseFace_not_reverse {i : Fin 4} {D E : HalfOpenLatticeBox 4}
    (hD : ∀ j, D.lower j < D.upper j) (hE : ∀ j, E.lower j < E.upper j)
    (hface : OrderedTransverseFace i D E) : ¬OrderedTransverseFace i E D := by
  obtain ⟨j, _, hj, htangent⟩ := hface
  rintro ⟨k, _, hk, _⟩
  by_cases hkj : k=j
  · subst k
    have hDj := hD j
    have hEj := hE j
    omega
  · have h := htangent k hkj
    omega

theorem negative_owner_anchor_unique {i : Fin 4} {D E : HalfOpenLatticeBox 4}
    (hD : ∀ j, D.lower j < D.upper j) (hE : ∀ j, E.lower j < E.upper j) {p q : Site 4}
    (hp : NegativeOwnerAtZero i (D.translate (-p)) (E.translate (-p)))
    (hq : NegativeOwnerAtZero i (D.translate (-q)) (E.translate (-q))) : p=q := by
  rcases hp.anchor_cases p with ⟨hp, hface⟩ | ⟨hp, hface⟩
  · rcases hq.anchor_cases q with ⟨hq, _⟩ | ⟨hq, hreverse⟩
    · exact hp.trans hq.symm
    · exact (orderedTransverseFace_not_reverse hD hE hface hreverse).elim
  · rcases hq.anchor_cases q with ⟨hq, hreverse⟩ | ⟨hq, _⟩
    · exact (orderedTransverseFace_not_reverse hE hD hface hreverse).elim
    · exact hp.trans hq.symm

theorem WholeClassRunTuple.owner_positive {nearFactor gap meshBound reach : ℕ}
    {P : Finset (Box 4)} {R : Box 4} {M base h0 A window N : ℕ}
    (data : WholeClassRunTuple P R M base h0 A window N) (F : RegulatedFaceFamily 4 nearFactor gap) (margin : ℕ)
    (hexcl : ∀ x phase, MarkedPlaneExclusion (MacroGridFaceMarked (F.boxAt x) R phase reach margin))
    (hmesh : ∀ j, (R j : ℕ) ≤ meshBound) (hreach : 2*meshBound ≤ reach)
    (x : FreeBinaryShift 4) (source : Site 4) (hreal : data.IsRealized F margin hexcl x source)
    (i : Fin 4) (hi : data.template.tails i ≠ 0) (D : Fin (data.route i hi).count) :
    ∀ j, (((data.route i hi).owner D).translate source).lower j < (((data.route i hi).owner D).translate source).upper j := by
  have hmem : ((data.route i hi).owner D).translate source ∈
      actualCarrierSlots F x (runGeometryCells ((data.route i hi).region.translate source)) := by
    rw [data.full_actual_owner_cover F margin hexcl hmesh hreach x source hreal i hi]
    exact Finset.mem_image.mpr ⟨D, Finset.mem_univ _, rfl⟩
  obtain ⟨u, _, hu⟩ := Finset.mem_image.mp hmem
  intro j
  have hw := (F.boxAt_width x u j).1
  rw [hu] at hw
  have hg : (0 : ℤ) ≤ gap := Nat.cast_nonneg _
  omega

theorem actual_candidate_code_readback {nearFactor gap reach : ℕ}
    (F : RegulatedFaceFamily 4 nearFactor gap) (x : FreeBinaryShift 4) (R : Box 4) (margin : ℕ) (anchor : Site 4)
    {code : ℕ} (hc : code ∈ actualRunCandidateCodes F R reach margin x anchor) :
    ∃ label : AllPhaseIncomingRunLabel F x R reach margin anchor,
      allPhaseIncomingRunCode F x R reach margin anchor label=code ∧
      decodeRunCandidateCoordinates R code=some (actualIncomingRunCoordinates F x R margin anchor label) := by
  let label := actualRunCandidateCodeEmbedding F R margin x anchor ⟨code, hc⟩
  have he := actualRunCandidateCodeEmbedding_code F R margin x anchor ⟨code, hc⟩
  change allPhaseIncomingRunCode F x R reach margin anchor label=code at he
  refine ⟨label, he, ?_⟩
  rw [← he]
  exact decode_actual_incoming_run_code F x R margin anchor label

theorem decoded_candidate_source_is_canonical {nearFactor gap reach : ℕ}
    (F : RegulatedFaceFamily 4 nearFactor gap) (x : FreeBinaryShift 4) (R : Box 4) (margin : ℕ) (anchor : Site 4)
    {code : ℕ} (hc : code ∈ actualRunCandidateCodes F R reach margin x anchor)
    {c : RunCandidateCoordinates R} (hdecode : decodeRunCandidateCoordinates R code=some c) :
    (F.boxAt x (anchor+c.source.lower)).lower=anchor+c.source.lower ∧
      c.source=(F.boxAt x (anchor+c.source.lower)).translate (-anchor) := by
  obtain ⟨label, _, hlabel⟩ := actual_candidate_code_readback F x R margin anchor hc
  have he : c=actualIncomingRunCoordinates F x R margin anchor label := Option.some.inj (hdecode.symm.trans hlabel)
  cases he
  have href := nearbyAssignedBoxes_lower_reference F x 5 anchor label.2.1.1.property
  have hs : anchor+(-anchor+label.2.1.1.val.lower)=label.2.1.1.val.lower := by abel
  change (F.boxAt x (anchor+(-anchor+label.2.1.1.val.lower))).lower=anchor+(-anchor+label.2.1.1.val.lower) ∧
    label.2.1.1.val.translate (-anchor)=(F.boxAt x (anchor+(-anchor+label.2.1.1.val.lower))).translate (-anchor)
  rw [hs, href]
  exact ⟨rfl, rfl⟩

end ContinuousRectangleTilings
