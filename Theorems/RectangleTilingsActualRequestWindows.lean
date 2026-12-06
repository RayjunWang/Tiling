import Theorems.RectangleTilingsActualRequestTargetReadback

/-!
# Finite windows for every nonzero actual request contribution

Compact support is derived from its real lower-corner owner and bounded
core sides. Original-run support is derived from its actual negative
face owner and both neighboring coarse boxes. No placement certificate
or assumed request-neighborhood bound is used.
-/

set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section

namespace ContinuousRectangleTilings

open scoped BigOperators Classical

def requestsOnAnchors {d : ℕ} (requests : Site d → Finset ℕ) (anchors : Finset (Site d)) :
    Finset (Σ p : Site d, ↥(requests p)) :=
  anchors.biUnion (fun p => (requests p).attach.image (fun code => Sigma.mk p code))

theorem mem_requestsOnAnchors {d : ℕ} (requests : Site d → Finset ℕ) (anchors : Finset (Site d))
    (r : Σ p : Site d, ↥(requests p)) : r ∈ requestsOnAnchors requests anchors ↔ r.1 ∈ anchors := by
  constructor
  · intro hr
    obtain ⟨p, hp, hcode⟩ := Finset.mem_biUnion.mp hr
    obtain ⟨code, _, he⟩ := Finset.mem_image.mp hcode
    exact congrArg Sigma.fst he ▸ hp
  · intro hr
    exact Finset.mem_biUnion.mpr ⟨r.1, hr, Finset.mem_image.mpr ⟨r.2, Finset.mem_attach _ _, rfl⟩⟩

theorem sum_requestsOnAnchors {d : ℕ} {G : Type*} [AddCommMonoid G]
    (requests : Site d → Finset ℕ) (anchors : Finset (Site d))
    (f : (Σ p : Site d, ↥(requests p)) → G) :
    (∑ r ∈ requestsOnAnchors requests anchors, f r) =
      ∑ p ∈ anchors, ∑ code : ↥(requests p), f ⟨p, code⟩ := by
  unfold requestsOnAnchors
  rw [Finset.sum_biUnion]
  · apply Finset.sum_congr rfl
    intro p _
    rw [Finset.sum_image]
    · congr 1
    · intro a _ b _ he
      exact Sigma.mk.inj_iff.mp he |>.2.eq
  · intro p hp q hq hpq
    apply Finset.disjoint_left.mpr
    intro r hrp hrq
    obtain ⟨a, _, hea⟩ := Finset.mem_image.mp hrp
    obtain ⟨b, _, heb⟩ := Finset.mem_image.mp hrq
    exact hpq (congrArg Sigma.fst (hea.trans heb.symm))

def actualRequestOwnerWindow {nearFactor gap : ℕ} (F : RegulatedFaceFamily 4 nearFactor gap)
    (reference : Site 4) : Finset (Site 4) :=
  (latticeCube 4 (14 * F.scale)).image (fun delta => reference + delta)

theorem mem_actualRequestOwnerWindow {nearFactor gap : ℕ} (F : RegulatedFaceFamily 4 nearFactor gap)
    (reference p : Site 4) : p ∈ actualRequestOwnerWindow F reference ↔ CoordinateDistLE (14 * F.scale) p reference := by
  constructor
  · intro hp
    obtain ⟨delta, hd, rfl⟩ := Finset.mem_image.mp hp
    intro i
    simpa only [Pi.add_apply, add_sub_cancel_left] using (mem_latticeCube delta).mp hd i
  · intro hp
    exact Finset.mem_image.mpr ⟨p - reference, (coordinateDistLE_iff_sub_mem_cube p reference).mp hp, by abel⟩

section

variable {nearFactor gap reach : ℕ} {P : Finset (Box 4)} {R : Box 4} {M base h0 A window N : ℕ}
    (F : RegulatedFaceFamily 4 nearFactor gap) (margin : ℕ)
    (selected : WholeClassSelectorFamily P R M base h0 A window N) (x : FreeBinaryShift 4)

theorem compact_request_anchor_in_ownerWindow (negative : Bool)
    (hsize : 3 * F.scale + (base + M + h0) ≤ 11 * F.scale)
    (r : ChosenCompactRequestIndex (reach := reach) F margin selected x) (reference : Site 4)
    (hne : (compactRequestSelectedClass (reach := reach) F margin selected x r).coreVector negative (F.boxAt x reference) ≠ 0) :
    r.1 ∈ actualRequestOwnerWindow F reference := by
  let c := chosenCompactCoordinates (reach := reach) F margin selected x r
  let cls := compactRequestSelectedClass (reach := reach) F margin selected x r
  have hc := chosenCompactCoordinates_spec (reach := reach) F margin selected x r
  have hs : selected c.sourcePhase c.rank x (r.1 + c.source.lower) = some cls.data := cls.selected_eq
  have hcore : c.IsChosenCompactCore (some cls.data) := by
    have h := hc.2
    rw [hs] at h
    exact h
  let U := runGeometryCells (runGeometryBox (r.1 + c.source.lower + cls.data.family.origin) cls.data.template.core)
  have hfragment : (actualCarrierFragment F x U (F.boxAt x reference)).Nonempty := by
    by_contra hn
    have hz : actualCarrierFragment F x U (F.boxAt x reference) = ∅ := Finset.not_nonempty_iff_eq_empty.mp hn
    apply hne
    change signedRunTransfer negative (finiteRegionCharge P (actualCarrierFragment F x U (F.boxAt x reference))) = 0
    rw [hz]
    cases negative <;> simp [finiteRegionCharge, signedRunTransfer]
  obtain ⟨z, hz⟩ := hfragment
  have hzU := (Finset.mem_filter.mp hz).1
  have hzOwner := (Finset.mem_filter.mp hz).2
  have himage := relativeCompactCoreRegion_atAnchor c cls.data r.1
  have hzimage : z ∈ (relativeCompactCoreRegion c cls.data).image (fun z => r.1 + z) := by
    rw [himage]
    exact hzU
  obtain ⟨w, hw, hzw⟩ := Finset.mem_image.mp hzimage
  have hcandidate := (mem_chosenCompactCoreRequests_iff F margin selected x r.1 r.2.val).mp r.2.property |>.1
  have hwbound := relativeCompactCoreRegion_bound F x margin r.1 c cls.data hcandidate hc.1 hcore w hw
  have hnear : CoordinateDistLE (11 * F.scale) z r.1 := by
    rw [← hzw]
    intro i
    have hb := (mem_latticeCube w).mp hwbound i
    have hsZ : (3 * F.scale + (base + M + h0) : ℕ) ≤ (11 * F.scale : ℤ) := by exact_mod_cast hsize
    simpa only [Pi.add_apply, add_sub_cancel_left] using hb.trans hsZ
  have hzref : z ∈ (F.boxAt x reference).cells := hzOwner ▸ F.boxAt_contains x z
  have hdist := hnear.symm.triangle (actual_coarse_site_near_reference F x reference hzref)
  apply (mem_actualRequestOwnerWindow F reference r.1).mpr
  exact hdist.mono (by omega)

theorem original_request_anchor_in_ownerWindow {meshBound : ℕ}
    (hexcl : ∀ x phase, MarkedPlaneExclusion (MacroGridFaceMarked (F.boxAt x) R phase reach margin))
    (hmesh : ∀ j, (R j : ℕ) ≤ meshBound) (hreach : 2 * meshBound ≤ reach)
    (hscale : ∀ j, (R j : ℕ) ≤ F.scale)
    (hvalid : ∀ phase rank x p, WholeClassProfileSelectionValid F margin hexcl phase rank x p (selected phase rank x p))
    (hM : ∀ C ∈ P, ∀ j : Fin 4, (C j : ℕ) ∣ M) (negative : Bool)
    (r : ChosenOriginalRunRequestIndex (reach := reach) F margin selected x) (reference : Site 4)
    (hne : (runRequestEquivSelectedNonzeroEdge F margin selected x hexcl hmesh hreach hscale hvalid r).ownerVector hM negative (F.boxAt x reference) ≠ 0) :
    r.1 ∈ actualRequestOwnerWindow F reference := by
  let e := runRequestEquivSelectedNonzeroEdge F margin selected x hexcl hmesh hreach hscale hvalid r
  obtain ⟨c, hd, hsource, _, _, hdesc⟩ :=
    run_request_equiv_represents F margin selected x hexcl hmesh hreach hscale hvalid r
  obtain ⟨hcan, c', hd', ha⟩ := (mem_chosenActiveRunRequests_iff F margin selected x r.1 r.2.val).mp r.2.property
  have hec : c' = c := Option.some.inj (hd'.symm.trans hd)
  subst c'
  cases hs : selected c.sourcePhase c.rank x (r.1 + c.source.lower) with
  | none => simp only [hs, RunCandidateCoordinates.IsChosenActiveEdge] at ha
  | some data =>
    rw [hs] at ha
    obtain ⟨_, _, i, _, _, _, _, _, _, _, hnegative⟩ := ha
    have hD := decoded_candidate_fromOwner_is_assigned F x R margin r.1 hcan hd
    have hE := decoded_candidate_toOwner_is_assigned F x R margin r.1 hcan hd
    have hnphysical : NegativeOwnerAtZero i ((c.fromOwner.translate r.1).translate (-r.1))
        ((c.toOwner.translate r.1).translate (-r.1)) := by
      simpa only [HalfOpenLatticeBox.translate_neg_cancel] using hnegative
    have howners := negative_owner_face_owners_in_chart_three F x r.1 hD hE hnphysical
    have htarget : F.boxAt x reference = c.fromOwner.translate r.1 ∨ F.boxAt x reference = c.toOwner.translate r.1 := by
      by_contra hnot
      have hf := congrArg (fun k => k.2.1) hdesc
      have ht := congrArg (fun k => k.2.2) hdesc
      change ((e.data.route e.edge.axis e.edge.active).owner e.edge.fromIndex).translate e.source = c.fromOwner.translate r.1 at hf
      change ((e.data.route e.edge.axis e.edge.active).owner e.edge.toIndex).translate e.source = c.toOwner.translate r.1 at ht
      have hnf : F.boxAt x reference ≠ c.fromOwner.translate r.1 := fun h => hnot (Or.inl h)
      have hnt : F.boxAt x reference ≠ c.toOwner.translate r.1 := fun h => hnot (Or.inr h)
      apply hne
      change e.ownerVector hM negative (F.boxAt x reference) = 0
      simp only [SelectedNonzeroRunEdgeIndex.ownerVector, WholeClassRunTuple.physicalEdgeVector, faceOwnerCharge,
        hf, ht, if_neg hnf, if_neg hnt, add_zero]
    have hmember : F.boxAt x reference ∈ nearbyAssignedBoxes F x 3 r.1 := by
      rcases htarget with h | h
      · exact h ▸ howners.1
      · exact h ▸ howners.2
    obtain ⟨z, hz, hznear⟩ := nearbyAssignedBoxes_site_witness F x 3 r.1 hmember
    have hzref : z ∈ (F.boxAt x reference).cells := hz ▸ F.boxAt_contains x z
    have hdist := hznear.symm.triangle (actual_coarse_site_near_reference F x reference hzref)
    apply (mem_actualRequestOwnerWindow F reference r.1).mpr
    exact hdist.mono (by omega)

end

end ContinuousRectangleTilings
