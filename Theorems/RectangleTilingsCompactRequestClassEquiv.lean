import Theorems.RectangleTilingsActualProtectedFamilyNormalization

/-!
# Exact compact request / selected class correspondence

This correspondence retains the physical macro source, source-relative
phase and both joint rank profiles. It is the reindexing datum for compact
currents, rather than a mere bound on the number of potential descriptors.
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
    (selected : WholeClassSelectorFamily P R M base h0 A window N) (x : FreeBinaryShift 4)

abbrev SelectedWholeClassIndex :=
  { key : Site 4 × (Offset R × JointRankCode) //
    (F.boxAt x key.1).lower = key.1 ∧ ∃ data, selected key.2.1 key.2.2 x key.1 = some data }

abbrev ChosenCompactRequestIndex :=
  Σ p : Site 4, ↥(chosenCompactCoreRequests (reach := reach) F margin selected x p)

def chosenCompactCoordinates (r : ChosenCompactRequestIndex (reach := reach) F margin selected x) : RunCandidateCoordinates R :=
  ((mem_chosenCompactCoreRequests_iff F margin selected x r.1 r.2.val).mp r.2.property).2.choose

theorem chosenCompactCoordinates_spec (r : ChosenCompactRequestIndex (reach := reach) F margin selected x) :
    decodeRunCandidateCoordinates R r.2.val = some (chosenCompactCoordinates (reach := reach) F margin selected x r) ∧
      (chosenCompactCoordinates (reach := reach) F margin selected x r).IsChosenCompactCore
        (selected (chosenCompactCoordinates (reach := reach) F margin selected x r).sourcePhase
          (chosenCompactCoordinates (reach := reach) F margin selected x r).rank x
          (r.1 + (chosenCompactCoordinates (reach := reach) F margin selected x r).source.lower)) :=
  ((mem_chosenCompactCoreRequests_iff F margin selected x r.1 r.2.val).mp r.2.property).2.choose_spec

def compactRequestSelectedClass (r : ChosenCompactRequestIndex (reach := reach) F margin selected x) :
    SelectedWholeClassIndex F selected x := by
  let c := chosenCompactCoordinates (reach := reach) F margin selected x r
  have hc := chosenCompactCoordinates_spec (reach := reach) F margin selected x r
  have hcandidate := (mem_chosenCompactCoreRequests_iff F margin selected x r.1 r.2.val).mp r.2.property |>.1
  have hcanonical := (decoded_candidate_source_is_canonical F x R margin r.1 hcandidate hc.1).1
  refine ⟨(r.1 + c.source.lower, c.sourcePhase, c.rank), hcanonical, ?_⟩
  cases hs : selected c.sourcePhase c.rank x (r.1 + c.source.lower) with
  | none =>
    have hh := hc.2
    rw [hs] at hh
    exact False.elim hh
  | some data => exact ⟨data, rfl⟩

theorem compactRequestSelectedClass_injective :
    Function.Injective (compactRequestSelectedClass (reach := reach) F margin selected x) := by
  intro r s he
  let c := chosenCompactCoordinates (reach := reach) F margin selected x r
  let e := chosenCompactCoordinates (reach := reach) F margin selected x s
  have hsrc := congrArg (fun t : SelectedWholeClassIndex F selected x => t.val.1) he
  have hphase := congrArg (fun t : SelectedWholeClassIndex F selected x => t.val.2.1) he
  have hrank := congrArg (fun t : SelectedWholeClassIndex F selected x => t.val.2.2) he
  change r.1 + c.source.lower = s.1 + e.source.lower at hsrc
  change c.sourcePhase = e.sourcePhase at hphase
  change c.rank = e.rank at hrank
  have hunique := chosen_compact_request_unique_of_class F x margin selected r.2.property s.2.property
    (chosenCompactCoordinates_spec (reach := reach) F margin selected x r).1
    (chosenCompactCoordinates_spec (reach := reach) F margin selected x s).1 hsrc hphase hrank
  rcases r with ⟨p, a⟩
  rcases s with ⟨q, b⟩
  have hp : p = q := hunique.1
  subst q
  have hab : a = b := Subtype.ext hunique.2
  cases hab
  rfl

theorem compactRequestSelectedClass_surjective
    {meshBound : ℕ}
    (hexcl : ∀ x phase, MarkedPlaneExclusion (MacroGridFaceMarked (F.boxAt x) R phase reach margin))
    (hmesh : ∀ j, (R j : ℕ) ≤ meshBound) (hreach : 2 * meshBound ≤ reach)
    (hscale : ∀ j, (R j : ℕ) ≤ F.scale)
    (hvalid : ∀ phase rank x p, WholeClassProfileSelectionValid F margin hexcl phase rank x p (selected phase rank x p)) :
    Function.Surjective (compactRequestSelectedClass (reach := reach) F margin selected x) := by
  intro cls
  obtain ⟨data, hdata⟩ := cls.property.2
  have hv := hvalid cls.val.2.1 cls.val.2.2 x cls.val.1
  rw [hdata] at hv
  have hselected : selected data.phase data.rank x cls.val.1 = some data := by
    rw [hv.2.1, hv.2.2]
    exact hdata
  obtain ⟨code, hcode, c, hdecode, hsource, hphase, hrank⟩ :=
    data.core_has_chosen_compact_request F margin hexcl hmesh hreach hscale selected x cls.val.1
      cls.property.1 hv.1 hselected
  let anchor := (F.boxAt x (cls.val.1 + data.family.origin)).lower
  let r : ChosenCompactRequestIndex (reach := reach) F margin selected x := ⟨anchor, ⟨code, hcode⟩⟩
  have hcoord : chosenCompactCoordinates (reach := reach) F margin selected x r = c :=
    Option.some.inj ((chosenCompactCoordinates_spec (reach := reach) F margin selected x r).1.symm.trans hdecode)
  refine ⟨r, Subtype.ext ?_⟩
  change (anchor + (chosenCompactCoordinates (reach := reach) F margin selected x r).source.lower,
    (chosenCompactCoordinates (reach := reach) F margin selected x r).sourcePhase,
    (chosenCompactCoordinates (reach := reach) F margin selected x r).rank) = cls.val
  rw [hcoord, hsource, hphase, hrank, hv.2.1, hv.2.2]
  apply Prod.ext
  · dsimp only [anchor]
    abel
  · rfl

def compactRequestEquivSelectedClass
    {meshBound : ℕ}
    (hexcl : ∀ x phase, MarkedPlaneExclusion (MacroGridFaceMarked (F.boxAt x) R phase reach margin))
    (hmesh : ∀ j, (R j : ℕ) ≤ meshBound) (hreach : 2 * meshBound ≤ reach)
    (hscale : ∀ j, (R j : ℕ) ≤ F.scale)
    (hvalid : ∀ phase rank x p, WholeClassProfileSelectionValid F margin hexcl phase rank x p (selected phase rank x p)) :
    ChosenCompactRequestIndex (reach := reach) F margin selected x ≃ SelectedWholeClassIndex F selected x :=
  Equiv.ofBijective (compactRequestSelectedClass (reach := reach) F margin selected x)
    ⟨compactRequestSelectedClass_injective (reach := reach) F margin selected x,
      compactRequestSelectedClass_surjective (reach := reach) F margin selected x hexcl hmesh hreach hscale hvalid⟩

end

end ContinuousRectangleTilings
