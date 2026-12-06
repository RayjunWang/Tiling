import Theorems.RectangleTilingsProtectedFamilyAssembly

/-!
# The actual selected compact-core request field

The unique kind-zero descriptor at the owner of the class origin records
the selected whole class. This filter is finite, locally constant and
equivariant, and every actual selected class contributes its literal core.
-/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

open scoped Topology Classical

def RunCandidateCoordinates.IsChosenCompactCore
    {P : Finset (Box 4)} {R : Box 4} {M base h0 A window N : ℕ}
    (c : RunCandidateCoordinates R) : Option (WholeClassRunTuple P R M base h0 A window N) → Prop
  | none => False
  | some data => data.phase = c.sourcePhase ∧ data.rank = c.rank ∧
      c.kind = 0 ∧ c.fromOwner = c.toOwner ∧ c.fromOwner.lower = 0 ∧
      c.source.lower + data.family.origin ∈ c.fromOwner.cells

def chosenCompactCoreTest {P : Finset (Box 4)} {R : Box 4} {M base h0 A window N : ℕ}
    (selected : WholeClassSelectorFamily P R M base h0 A window N)
    (x : FreeBinaryShift 4) (anchor : Site 4) (code : ℕ) : Bool :=
  match decodeRunCandidateCoordinates R code with
  | none => false
  | some c => decide (c.IsChosenCompactCore (selected c.sourcePhase c.rank x (anchor + c.source.lower)))

theorem chosenCompactCoreTest_isLocallyConstant
    {P : Finset (Box 4)} {R : Box 4} {M base h0 A window N : ℕ}
    (selected : WholeClassSelectorFamily P R M base h0 A window N)
    (hlocal : ∀ phase rank p, IsLocallyConstant (fun x => selected phase rank x p))
    (anchor : Site 4) (code : ℕ) :
    IsLocallyConstant (fun x => chosenCompactCoreTest selected x anchor code) := by
  cases hc : decodeRunCandidateCoordinates R code with
  | none => simp only [chosenCompactCoreTest, hc]; exact IsLocallyConstant.const false
  | some c =>
    simp only [chosenCompactCoreTest, hc]
    exact (hlocal c.sourcePhase c.rank (anchor + c.source.lower)).comp
      (fun data => decide (c.IsChosenCompactCore data))

theorem chosenCompactCoreTest_translate
    {P : Finset (Box 4)} {R : Box 4} {M base h0 A window N : ℕ}
    (selected : WholeClassSelectorFamily P R M base h0 A window N)
    (hshift : ∀ phase rank g x p, selected phase rank (shiftFree g x) (g + p) = selected phase rank x p)
    (g anchor : Site 4) (x : FreeBinaryShift 4) (code : ℕ) :
    chosenCompactCoreTest selected (shiftFree g x) (g + anchor) code = chosenCompactCoreTest selected x anchor code := by
  cases hc : decodeRunCandidateCoordinates R code with
  | none => simp only [chosenCompactCoreTest, hc]
  | some c =>
    simp only [chosenCompactCoreTest, hc]
    rw [show g + anchor + c.source.lower = g + (anchor + c.source.lower) by abel, hshift]

def chosenCompactCoreRequests {nearFactor gap reach : ℕ} {P : Finset (Box 4)} {R : Box 4}
    {M base h0 A window N : ℕ} (F : RegulatedFaceFamily 4 nearFactor gap) (margin : ℕ)
    (selected : WholeClassSelectorFamily P R M base h0 A window N)
    (x : FreeBinaryShift 4) (anchor : Site 4) : Finset ℕ :=
  (actualRunCandidateCodes F R reach margin x anchor).filter (fun code => chosenCompactCoreTest selected x anchor code = true)

theorem chosenCompactCoreRequests_isLocallyConstant
    {nearFactor gap reach : ℕ} {P : Finset (Box 4)} {R : Box 4} {M base h0 A window N : ℕ}
    (F : RegulatedFaceFamily 4 nearFactor gap) (margin : ℕ)
    (hexcl : ∀ x phase, MarkedPlaneExclusion (MacroGridFaceMarked (F.boxAt x) R phase reach margin))
    (hscale : ∀ j, (R j : ℕ) ≤ F.scale)
    (selected : WholeClassSelectorFamily P R M base h0 A window N)
    (hlocal : ∀ phase rank p, IsLocallyConstant (fun x => selected phase rank x p)) (anchor : Site 4) :
    IsLocallyConstant (fun x => chosenCompactCoreRequests (reach := reach) F margin selected x anchor) :=
  isLocallyConstant_finset_filter _ (actualRunCandidateCodes_isLocallyConstant F R margin hscale hexcl anchor) _
    (chosenCompactCoreTest_isLocallyConstant selected hlocal anchor)

theorem chosenCompactCoreRequests_translate
    {nearFactor gap reach : ℕ} {P : Finset (Box 4)} {R : Box 4} {M base h0 A window N : ℕ}
    (F : RegulatedFaceFamily 4 nearFactor gap) (margin : ℕ)
    (hexcl : ∀ x phase, MarkedPlaneExclusion (MacroGridFaceMarked (F.boxAt x) R phase reach margin))
    (hscale : ∀ j, (R j : ℕ) ≤ F.scale)
    (selected : WholeClassSelectorFamily P R M base h0 A window N)
    (hshift : ∀ phase rank g x p, selected phase rank (shiftFree g x) (g + p) = selected phase rank x p)
    (g anchor : Site 4) (x : FreeBinaryShift 4) :
    chosenCompactCoreRequests (reach := reach) F margin selected (shiftFree g x) (g + anchor) =
      chosenCompactCoreRequests (reach := reach) F margin selected x anchor := by
  simp only [chosenCompactCoreRequests, actualRunCandidateCodes_translate F R margin hscale hexcl,
    chosenCompactCoreTest_translate selected hshift]

theorem mem_chosenCompactCoreRequests_iff
    {nearFactor gap reach : ℕ} {P : Finset (Box 4)} {R : Box 4} {M base h0 A window N : ℕ}
    (F : RegulatedFaceFamily 4 nearFactor gap) (margin : ℕ)
    (selected : WholeClassSelectorFamily P R M base h0 A window N)
    (x : FreeBinaryShift 4) (anchor : Site 4) (code : ℕ) :
    code ∈ chosenCompactCoreRequests (reach := reach) F margin selected x anchor ↔
      code ∈ actualRunCandidateCodes F R reach margin x anchor ∧ ∃ c,
        decodeRunCandidateCoordinates R code = some c ∧
        c.IsChosenCompactCore (selected c.sourcePhase c.rank x (anchor + c.source.lower)) := by
  rw [chosenCompactCoreRequests, Finset.mem_filter]
  apply and_congr Iff.rfl
  cases hc : decodeRunCandidateCoordinates R code <;> simp [chosenCompactCoreTest, hc]

theorem chosenCompactCoreRequests_actual_readback
    {nearFactor gap reach : ℕ} {P : Finset (Box 4)} {R : Box 4} {M base h0 A window N : ℕ}
    (F : RegulatedFaceFamily 4 nearFactor gap) (margin : ℕ)
    (hexcl : ∀ x phase, MarkedPlaneExclusion (MacroGridFaceMarked (F.boxAt x) R phase reach margin))
    (selected : WholeClassSelectorFamily P R M base h0 A window N)
    (hvalid : ∀ phase rank x p, WholeClassProfileSelectionValid F margin hexcl phase rank x p (selected phase rank x p))
    (x : FreeBinaryShift 4) (anchor : Site 4) {code : ℕ}
    (hcode : code ∈ chosenCompactCoreRequests (reach := reach) F margin selected x anchor) :
    ∃ c : RunCandidateCoordinates R, ∃ data : WholeClassRunTuple P R M base h0 A window N,
      decodeRunCandidateCoordinates R code = some c ∧
      selected c.sourcePhase c.rank x (anchor + c.source.lower) = some data ∧
      data.IsRealized F margin hexcl x (anchor + c.source.lower) ∧ c.IsChosenCompactCore (some data) := by
  obtain ⟨_, c, hc, hcore⟩ := (mem_chosenCompactCoreRequests_iff F margin selected x anchor code).mp hcode
  cases hs : selected c.sourcePhase c.rank x (anchor + c.source.lower) with
  | none => simp only [hs, RunCandidateCoordinates.IsChosenCompactCore] at hcore
  | some data =>
    have hv := hvalid c.sourcePhase c.rank x (anchor + c.source.lower)
    rw [hs] at hv
    exact ⟨c, data, hc, hs, hv.1, by simpa only [hs] using hcore⟩

theorem WholeClassRunTuple.core_has_chosen_compact_request
    {nearFactor gap meshBound reach : ℕ} {P : Finset (Box 4)} {R : Box 4} {M base h0 A window N : ℕ}
    (data : WholeClassRunTuple P R M base h0 A window N)
    (F : RegulatedFaceFamily 4 nearFactor gap) (margin : ℕ)
    (hexcl : ∀ x phase, MarkedPlaneExclusion (MacroGridFaceMarked (F.boxAt x) R phase reach margin))
    (hmesh : ∀ j, (R j : ℕ) ≤ meshBound) (hreach : 2 * meshBound ≤ reach)
    (hscale : ∀ j, (R j : ℕ) ≤ F.scale)
    (selected : WholeClassSelectorFamily P R M base h0 A window N)
    (x : FreeBinaryShift 4) (source : Site 4) (hcanonical : (F.boxAt x source).lower = source)
    (hreal : data.IsRealized F margin hexcl x source)
    (hselected : selected data.phase data.rank x source = some data) :
    let anchor := (F.boxAt x (source + data.family.origin)).lower
    ∃ code ∈ chosenCompactCoreRequests (reach := reach) F margin selected x anchor,
      ∃ c : RunCandidateCoordinates R, decodeRunCandidateCoordinates R code = some c ∧
        c.source.lower = source - anchor ∧ c.sourcePhase = data.phase ∧ c.rank = data.rank := by
  let owner := F.boxAt x (source + data.family.origin)
  let anchor := owner.lower
  obtain ⟨phase, label, hphase, hsource, hrank, hfrom, hkind, hto, hcode⟩ :=
    data.exists_actual_incoming_core_encoding F margin hexcl hmesh hreach hscale x source hcanonical hreal
  let allLabel : AllPhaseIncomingRunLabel F x R reach margin anchor := ⟨phase, label⟩
  let c := actualIncomingRunCoordinates F x R margin anchor allLabel
  let code := allPhaseIncomingRunCode F x R reach margin anchor allLabel
  have hs : c.source.lower = source - anchor := by
    change -anchor + label.1.1.val.lower = source - anchor
    rw [hsource, hcanonical]
    abel
  have hsa : anchor + c.source.lower = source := by rw [hs]; abel
  have hp : c.sourcePhase = data.phase := by
    rw [actualIncomingRunCoordinates_sourcePhase]
    change relativeRunPhase R phase label.1.1.val.lower = data.phase
    rw [hsource, hcanonical]
    exact hphase
  have hr : c.rank = data.rank := hrank
  have hf : c.fromOwner = owner.translate (-anchor) := by
    change label.1.2.2.1.val.translate (-anchor) = _
    rw [hfrom]
  have ht : c.toOwner = owner.translate (-anchor) := by
    change label.2.val.translate (-anchor) = _
    rw [hto]
  have hcore : c.IsChosenCompactCore (some data) := by
    refine ⟨hp.symm, hr.symm, hkind, hf.trans ht.symm, ?_, ?_⟩
    · rw [hf]
      exact neg_add_cancel _
    · rw [hf, hs]
      have hz : -anchor + (source + data.family.origin) ∈ (owner.translate (-anchor)).cells :=
        (owner.mem_translate_iff (-anchor) (source + data.family.origin)).mpr
          (F.boxAt_contains x (source + data.family.origin))
      convert hz using 1
      abel
  have hchoose : selected c.sourcePhase c.rank x (anchor + c.source.lower) = some data := by
    rw [hp, hr, hsa]
    exact hselected
  have hmem : code ∈ chosenCompactCoreRequests (reach := reach) F margin selected x anchor := by
    apply (mem_chosenCompactCoreRequests_iff F margin selected x anchor code).mpr
    refine ⟨hcode, c, decode_actual_incoming_run_code F x R margin anchor allLabel, ?_⟩
    rw [hchoose]
    exact hcore
  exact ⟨code, hmem, c, decode_actual_incoming_run_code F x R margin anchor allLabel, hs, hp, hr⟩

theorem chosenCompactCoreRequests_card_le
    {nearFactor gap reach : ℕ} {P : Finset (Box 4)} {R : Box 4} {M base h0 A window N : ℕ}
    (F : RegulatedFaceFamily 4 nearFactor gap) (margin : ℕ)
    (selected : WholeClassSelectorFamily P R M base h0 A window N)
    (hscale : ∀ j, (R j : ℕ) ≤ F.scale) (hreach : reach ≤ A * F.scale)
    (x : FreeBinaryShift 4) (anchor : Site 4) :
    (chosenCompactCoreRequests (reach := reach) F margin selected x anchor).card ≤
      volume R * incomingRunTransferLoadBound 4 A :=
  (Finset.card_filter_le _ _).trans (actualRunCandidateCodes_card_le F R margin A hscale hreach x anchor)

theorem chosenCompactCoreRequests_canonical
    {nearFactor gap reach : ℕ} {P : Finset (Box 4)} {R : Box 4} {M base h0 A window N : ℕ}
    (F : RegulatedFaceFamily 4 nearFactor gap) (margin : ℕ)
    (selected : WholeClassSelectorFamily P R M base h0 A window N)
    (x : FreeBinaryShift 4) (anchor : Site 4)
    (hne : (chosenCompactCoreRequests (reach := reach) F margin selected x anchor).Nonempty) :
    (F.boxAt x anchor).lower = anchor :=
  actualRunCandidateCodes_canonical F R margin x anchor
    (hne.mono (Finset.filter_subset _ _))

theorem decoded_candidate_fromOwner_is_assigned {nearFactor gap reach : ℕ}
    (F : RegulatedFaceFamily 4 nearFactor gap) (x : FreeBinaryShift 4) (R : Box 4)
    (margin : ℕ) (anchor : Site 4) {code : ℕ}
    (hc : code ∈ actualRunCandidateCodes F R reach margin x anchor)
    {c : RunCandidateCoordinates R} (hdecode : decodeRunCandidateCoordinates R code = some c) :
    ∃ w, F.boxAt x w = c.fromOwner.translate anchor := by
  obtain ⟨label, _, hlabel⟩ := actual_candidate_code_readback F x R margin anchor hc
  have he : c = actualIncomingRunCoordinates F x R margin anchor label :=
    Option.some.inj (hdecode.symm.trans hlabel)
  cases he
  have hr := actualWitnessChart_real (F.boxAt x) R label.1 reach
    (ownerProfileOrigins (actualOwnerIndexDomain F x R label.1 label.2.1.1.val.lower))
    label.2.1.2.2.1.property
  change ∃ w, F.boxAt x w = (label.2.1.2.2.1.val.translate (-anchor)).translate anchor
  rw [HalfOpenLatticeBox.translate_add, add_neg_cancel]
  simpa only [HalfOpenLatticeBox.translate_zero] using hr

/-- Readback proves that this request is at the actual owner of its core
origin, as opposed to merely a nearby candidate owner. -/
theorem chosen_compact_core_owner_readback
    {nearFactor gap reach : ℕ} {P : Finset (Box 4)} {R : Box 4} {M base h0 A window N : ℕ}
    (F : RegulatedFaceFamily 4 nearFactor gap) (x : FreeBinaryShift 4) (margin : ℕ)
    (anchor : Site 4) {code : ℕ} {c : RunCandidateCoordinates R}
    {data : WholeClassRunTuple P R M base h0 A window N}
    (hc : code ∈ actualRunCandidateCodes F R reach margin x anchor)
    (hdecode : decodeRunCandidateCoordinates R code = some c)
    (hcore : c.IsChosenCompactCore (some data)) :
    F.boxAt x (anchor + c.source.lower + data.family.origin) = c.fromOwner.translate anchor ∧
      (F.boxAt x (anchor + c.source.lower + data.family.origin)).lower = anchor := by
  obtain ⟨w, hw⟩ := decoded_candidate_fromOwner_is_assigned F x R margin anchor hc hdecode
  have hz : anchor + c.source.lower + data.family.origin ∈ (F.boxAt x w).cells := by
    rw [hw]
    have hz := (c.fromOwner.mem_translate_iff anchor (c.source.lower + data.family.origin)).mpr hcore.2.2.2.2.2
    simpa only [add_assoc] using hz
  have he := (F.boxAt_agrees_on_box x hz).trans hw
  refine ⟨he, ?_⟩
  rw [he]
  change anchor + c.fromOwner.lower = anchor
  rw [hcore.2.2.2.2.1, add_zero]

end ContinuousRectangleTilings
