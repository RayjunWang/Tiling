import Theorems.RectangleTilingsChosenRunCandidateLabels

/-!
# Actual active requests read back from the full candidate descriptor

A numerical candidate code fixes its relative macro source, relative
phase, joint class rank, axis and both directed owner slots. It tests the
coherent whole-class selector at that source. Activity is a literal
nonzero chosen edge with the target at the oriented negative owner.
-/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

open scoped BigOperators Topology Classical

abbrev JointRankCode := (Fin 4 → ℕ) × (Fin 4 → ℕ)

structure RunCandidateCoordinates (R : Box 4) where
  phase : Offset R
  source : HalfOpenLatticeBox 4
  rank : JointRankCode
  fromOwner : HalfOpenLatticeBox 4
  kind : Fin 5
  toOwner : HalfOpenLatticeBox 4

def boxOfEndpointPair (p : Site 4 × Site 4) : HalfOpenLatticeBox 4 := ⟨p.1, p.2⟩

def runCandidateCoordinatesOfDescriptor (R : Box 4) (d : Offset R × ActualRunRelativeDescriptor 4) : RunCandidateCoordinates R :=
  ⟨d.1, boxOfEndpointPair d.2.1, d.2.2.1, boxOfEndpointPair d.2.2.2.1, d.2.2.2.2.1,
    boxOfEndpointPair d.2.2.2.2.2⟩

def decodeRunCandidateCoordinates (R : Box 4) (code : ℕ) : Option (RunCandidateCoordinates R) :=
  ((Encodable.decode code) : Option (Offset R × ActualRunRelativeDescriptor 4)).map (runCandidateCoordinatesOfDescriptor R)

def RunCandidateCoordinates.sourcePhase {R : Box 4} (c : RunCandidateCoordinates R) : Offset R :=
  relativeRunPhase R c.phase c.source.lower

def NegativeOwnerAtZero (i : Fin 4) (D E : HalfOpenLatticeBox 4) : Prop :=
  ∃ j : Fin 4, j ≠ i ∧
    (∀ k ≠ j, max (D.lower k) (E.lower k) < min (D.upper k) (E.upper k)) ∧
    ((D.upper j=E.lower j ∧ D.lower=0) ∨ (E.upper j=D.lower j ∧ E.lower=0))

def RunCandidateCoordinates.IsChosenActiveEdge {P : Finset (Box 4)} {R : Box 4} {M base h0 A window N : ℕ}
    (c : RunCandidateCoordinates R) : Option (WholeClassRunTuple P R M base h0 A window N) → Prop
  | none => False
  | some data => data.phase=c.sourcePhase ∧ data.rank=c.rank ∧
      ∃ i : Fin 4, ∃ hi : data.template.tails i ≠ 0,
      ∃ D E : Fin (data.route i hi).count,
        c.kind=i.succ ∧ ((data.route i hi).owner D).translate c.source.lower=c.fromOwner ∧
        ((data.route i hi).owner E).translate c.source.lower=c.toOwner ∧
        (data.route i hi).weight D E ≠ 0 ∧ NegativeOwnerAtZero i c.fromOwner c.toOwner

abbrev WholeClassSelectorFamily (P : Finset (Box 4)) (R : Box 4) (M base h0 A window N : ℕ) :=
  Offset R → JointRankCode → FreeBinaryShift 4 → Site 4 → Option (WholeClassRunTuple P R M base h0 A window N)

def chosenActiveRunTest {P : Finset (Box 4)} {R : Box 4} {M base h0 A window N : ℕ}
    (selected : WholeClassSelectorFamily P R M base h0 A window N) (x : FreeBinaryShift 4) (anchor : Site 4) (code : ℕ) : Bool :=
  match decodeRunCandidateCoordinates R code with
  | none => false
  | some c => decide (c.IsChosenActiveEdge (selected c.sourcePhase c.rank x (anchor+c.source.lower)))

theorem chosenActiveRunTest_isLocallyConstant {P : Finset (Box 4)} {R : Box 4} {M base h0 A window N : ℕ}
    (selected : WholeClassSelectorFamily P R M base h0 A window N)
    (hlocal : ∀ phase rank p, IsLocallyConstant (fun x => selected phase rank x p)) (anchor : Site 4) (code : ℕ) :
    IsLocallyConstant (fun x => chosenActiveRunTest selected x anchor code) := by
  cases hc : decodeRunCandidateCoordinates R code with
  | none => simp only [chosenActiveRunTest, hc]; exact IsLocallyConstant.const false
  | some c =>
    simp only [chosenActiveRunTest, hc]
    exact (hlocal c.sourcePhase c.rank (anchor+c.source.lower)).comp (fun data => decide (c.IsChosenActiveEdge data))

theorem chosenActiveRunTest_translate {P : Finset (Box 4)} {R : Box 4} {M base h0 A window N : ℕ}
    (selected : WholeClassSelectorFamily P R M base h0 A window N)
    (hshift : ∀ phase rank g x p, selected phase rank (shiftFree g x) (g+p)=selected phase rank x p)
    (g anchor : Site 4) (x : FreeBinaryShift 4) (code : ℕ) :
    chosenActiveRunTest selected (shiftFree g x) (g+anchor) code = chosenActiveRunTest selected x anchor code := by
  cases hc : decodeRunCandidateCoordinates R code with
  | none => simp only [chosenActiveRunTest, hc]
  | some c =>
    simp only [chosenActiveRunTest, hc]
    rw [show g+anchor+c.source.lower=g+(anchor+c.source.lower) by abel, hshift]

theorem isLocallyConstant_finset_filter {X κ : Type*} [TopologicalSpace X] [DecidableEq κ]
    (s : X → Finset κ) (hs : IsLocallyConstant s) (test : X → κ → Bool)
    (htest : ∀ k, IsLocallyConstant (fun x => test x k)) :
    IsLocallyConstant (fun x => (s x).filter (fun k => test x k=true)) := by
  apply (IsLocallyConstant.iff_eventually_eq _).mpr
  intro x
  have ht (k : ↥(s x)) : ∀ᶠ y in 𝓝 x, test y k.val=test x k.val := (htest k.val).eventually_eq x
  filter_upwards [hs.eventually_eq x, Filter.eventually_all.mpr ht] with y hy htest'
  rw [hy]
  apply Finset.filter_congr
  intro k hk
  rw [htest' ⟨k, hk⟩]

def chosenActiveRunRequests {nearFactor gap reach : ℕ} {P : Finset (Box 4)} {R : Box 4} {M base h0 A window N : ℕ}
    (F : RegulatedFaceFamily 4 nearFactor gap) (margin : ℕ)
    (selected : WholeClassSelectorFamily P R M base h0 A window N) (x : FreeBinaryShift 4) (anchor : Site 4) : Finset ℕ :=
  (actualRunCandidateCodes F R reach margin x anchor).filter (fun code => chosenActiveRunTest selected x anchor code=true)

theorem chosenActiveRunRequests_subset {nearFactor gap reach : ℕ} {P : Finset (Box 4)} {R : Box 4} {M base h0 A window N : ℕ}
    (F : RegulatedFaceFamily 4 nearFactor gap) (margin : ℕ)
    (selected : WholeClassSelectorFamily P R M base h0 A window N) (x : FreeBinaryShift 4) (anchor : Site 4) :
    chosenActiveRunRequests (reach:=reach) F margin selected x anchor ⊆ actualRunCandidateCodes F R reach margin x anchor :=
  Finset.filter_subset _ _

theorem chosenActiveRunRequests_isLocallyConstant {nearFactor gap reach : ℕ} {P : Finset (Box 4)} {R : Box 4} {M base h0 A window N : ℕ}
    (F : RegulatedFaceFamily 4 nearFactor gap) (margin : ℕ)
    (hexcl : ∀ x phase, MarkedPlaneExclusion (MacroGridFaceMarked (F.boxAt x) R phase reach margin))
    (hscale : ∀ j, (R j : ℕ) ≤ F.scale) (selected : WholeClassSelectorFamily P R M base h0 A window N)
    (hlocal : ∀ phase rank p, IsLocallyConstant (fun x => selected phase rank x p)) (anchor : Site 4) :
    IsLocallyConstant (fun x => chosenActiveRunRequests (reach:=reach) F margin selected x anchor) :=
  isLocallyConstant_finset_filter _ (actualRunCandidateCodes_isLocallyConstant F R margin hscale hexcl anchor) _
    (chosenActiveRunTest_isLocallyConstant selected hlocal anchor)

theorem chosenActiveRunRequests_translate {nearFactor gap reach : ℕ} {P : Finset (Box 4)} {R : Box 4} {M base h0 A window N : ℕ}
    (F : RegulatedFaceFamily 4 nearFactor gap) (margin : ℕ)
    (hexcl : ∀ x phase, MarkedPlaneExclusion (MacroGridFaceMarked (F.boxAt x) R phase reach margin))
    (hscale : ∀ j, (R j : ℕ) ≤ F.scale) (selected : WholeClassSelectorFamily P R M base h0 A window N)
    (hshift : ∀ phase rank g x p, selected phase rank (shiftFree g x) (g+p)=selected phase rank x p)
    (g anchor : Site 4) (x : FreeBinaryShift 4) :
    chosenActiveRunRequests (reach:=reach) F margin selected (shiftFree g x) (g+anchor) =
      chosenActiveRunRequests (reach:=reach) F margin selected x anchor := by
  simp only [chosenActiveRunRequests, actualRunCandidateCodes_translate F R margin hscale hexcl,
    chosenActiveRunTest_translate selected hshift]

theorem chosenActiveRunRequests_card_le {nearFactor gap reach : ℕ} {P : Finset (Box 4)} {R : Box 4} {M base h0 A window N : ℕ}
    (F : RegulatedFaceFamily 4 nearFactor gap) (margin : ℕ) (selected : WholeClassSelectorFamily P R M base h0 A window N)
    (hscale : ∀ j, (R j : ℕ) ≤ F.scale) (hreach : reach ≤ A*F.scale) (x : FreeBinaryShift 4) (anchor : Site 4) :
    (chosenActiveRunRequests (reach:=reach) F margin selected x anchor).card ≤ volume R*incomingRunTransferLoadBound 4 A :=
  (Finset.card_filter_le _ _).trans (actualRunCandidateCodes_card_le F R margin A hscale hreach x anchor)

theorem chosenActiveRunRequests_canonical {nearFactor gap reach : ℕ} {P : Finset (Box 4)} {R : Box 4} {M base h0 A window N : ℕ}
    (F : RegulatedFaceFamily 4 nearFactor gap) (margin : ℕ) (selected : WholeClassSelectorFamily P R M base h0 A window N)
    (x : FreeBinaryShift 4) (anchor : Site 4)
    (hne : (chosenActiveRunRequests (reach:=reach) F margin selected x anchor).Nonempty) : (F.boxAt x anchor).lower=anchor :=
  actualRunCandidateCodes_canonical F R margin x anchor (hne.mono (chosenActiveRunRequests_subset F margin selected x anchor))

theorem mem_chosenActiveRunRequests_iff {nearFactor gap reach : ℕ} {P : Finset (Box 4)} {R : Box 4} {M base h0 A window N : ℕ}
    (F : RegulatedFaceFamily 4 nearFactor gap) (margin : ℕ) (selected : WholeClassSelectorFamily P R M base h0 A window N)
    (x : FreeBinaryShift 4) (anchor : Site 4) (code : ℕ) :
    code ∈ chosenActiveRunRequests (reach:=reach) F margin selected x anchor ↔
      code ∈ actualRunCandidateCodes F R reach margin x anchor ∧ ∃ c,
        decodeRunCandidateCoordinates R code=some c ∧
        c.IsChosenActiveEdge (selected c.sourcePhase c.rank x (anchor+c.source.lower)) := by
  rw [chosenActiveRunRequests, Finset.mem_filter]
  apply and_congr Iff.rfl
  cases hc : decodeRunCandidateCoordinates R code <;> simp only [chosenActiveRunTest, hc]
  · simp
  · simp

def actualWholeClassSelectorFamily {nearFactor gap meshBound reach M base h0 A : ℕ}
    (F : RegulatedFaceFamily 4 nearFactor gap) (P : Finset (Box 4)) (R : Box 4) (margin : ℕ)
    (hexcl : ∀ x phase, MarkedPlaneExclusion (MacroGridFaceMarked (F.boxAt x) R phase reach margin))
    (h0pos : 0 < h0) (hMpos : 0 < M) (hminmesh : ∀ j, h0 ≤ (R j : ℕ))
    (hmesh : ∀ j, (R j : ℕ) ≤ meshBound) (hmeshBase : 2*meshBound ≤ base) (hreach : 2*meshBound ≤ reach)
    (hscale : ∀ j, (R j : ℕ) ≤ F.scale) (hreachScale : reach ≤ A*F.scale)
    (hP : TwoAxisCondition P) (original : ↥P)
    (hAR : ∀ j, (original.val j : ℤ) ∣ (R j : ℤ)) (hM : ∀ C ∈ P, ∀ j : Fin 4, (C j : ℕ) ∣ M) :
    WholeClassSelectorFamily P R M base h0 A (reach+5*F.scale) (actualCoarseChartBound 4 (4+A)) :=
  fun phase rank => (exists_actual_coherent_whole_class_selection F P R margin hexcl h0pos hMpos hminmesh
    hmesh hmeshBase hreach hscale hreachScale hP original hAR hM phase rank).choose

theorem actualWholeClassSelectorFamily_spec {nearFactor gap meshBound reach M base h0 A : ℕ}
    (F : RegulatedFaceFamily 4 nearFactor gap) (P : Finset (Box 4)) (R : Box 4) (margin : ℕ)
    (hexcl : ∀ x phase, MarkedPlaneExclusion (MacroGridFaceMarked (F.boxAt x) R phase reach margin))
    (h0pos : 0 < h0) (hMpos : 0 < M) (hminmesh : ∀ j, h0 ≤ (R j : ℕ))
    (hmesh : ∀ j, (R j : ℕ) ≤ meshBound) (hmeshBase : 2*meshBound ≤ base) (hreach : 2*meshBound ≤ reach)
    (hscale : ∀ j, (R j : ℕ) ≤ F.scale) (hreachScale : reach ≤ A*F.scale)
    (hP : TwoAxisCondition P) (original : ↥P)
    (hAR : ∀ j, (original.val j : ℤ) ∣ (R j : ℤ)) (hM : ∀ C ∈ P, ∀ j : Fin 4, (C j : ℕ) ∣ M) :
    let selected := actualWholeClassSelectorFamily F P R margin hexcl h0pos hMpos hminmesh hmesh hmeshBase hreach
      hscale hreachScale hP original hAR hM
    (∀ phase rank x p, WholeClassProfileSelectionValid F margin hexcl phase rank x p (selected phase rank x p)) ∧
    (∀ phase rank p, IsLocallyConstant (fun x => selected phase rank x p)) ∧
    (∀ phase rank g x p, selected phase rank (shiftFree g x) (g+p)=selected phase rank x p) := by
  refine ⟨?_, ?_, ?_⟩
  · intro phase rank x p
    exact (exists_actual_coherent_whole_class_selection F P R margin hexcl h0pos hMpos hminmesh hmesh hmeshBase hreach
      hscale hreachScale hP original hAR hM phase rank).choose_spec.1 x p
  · intro phase rank p
    exact (exists_actual_coherent_whole_class_selection F P R margin hexcl h0pos hMpos hminmesh hmesh hmeshBase hreach
      hscale hreachScale hP original hAR hM phase rank).choose_spec.2.1 p
  · intro phase rank g x p
    exact (exists_actual_coherent_whole_class_selection F P R margin hexcl h0pos hMpos hminmesh hmesh hmeshBase hreach
      hscale hreachScale hP original hAR hM phase rank).choose_spec.2.2.1 g x p

theorem chosenActiveRunRequests_actual_readback {nearFactor gap reach : ℕ} {P : Finset (Box 4)} {R : Box 4} {M base h0 A window N : ℕ}
    (F : RegulatedFaceFamily 4 nearFactor gap) (margin : ℕ)
    (hexcl : ∀ x phase, MarkedPlaneExclusion (MacroGridFaceMarked (F.boxAt x) R phase reach margin))
    (selected : WholeClassSelectorFamily P R M base h0 A window N)
    (hvalid : ∀ phase rank x p, WholeClassProfileSelectionValid F margin hexcl phase rank x p (selected phase rank x p))
    (x : FreeBinaryShift 4) (anchor : Site 4) {code : ℕ}
    (hcode : code ∈ chosenActiveRunRequests (reach:=reach) F margin selected x anchor) :
    ∃ c : RunCandidateCoordinates R, ∃ data : WholeClassRunTuple P R M base h0 A window N,
      decodeRunCandidateCoordinates R code=some c ∧ selected c.sourcePhase c.rank x (anchor+c.source.lower)=some data ∧
      data.IsRealized F margin hexcl x (anchor+c.source.lower) ∧ c.IsChosenActiveEdge (some data) := by
  obtain ⟨_, c, hc, hedge⟩ := (mem_chosenActiveRunRequests_iff F margin selected x anchor code).mp hcode
  cases hs : selected c.sourcePhase c.rank x (anchor+c.source.lower) with
  | none => simp only [hs, RunCandidateCoordinates.IsChosenActiveEdge] at hedge
  | some data =>
    have hv := hvalid c.sourcePhase c.rank x (anchor+c.source.lower)
    rw [hs] at hv
    exact ⟨c, data, hc, hs, hv.1, by simpa only [hs] using hedge⟩

structure ChosenDirectedRunEdge {P : Finset (Box 4)} {R : Box 4} {M base h0 A window N : ℕ}
    (data : WholeClassRunTuple P R M base h0 A window N) where
  axis : Fin 4
  active : data.template.tails axis ≠ 0
  fromIndex : Fin (data.route axis active).count
  toIndex : Fin (data.route axis active).count

def chosenDirectedEdgeDescriptor {P : Finset (Box 4)} {R : Box 4} {M base h0 A window N : ℕ}
    (data : WholeClassRunTuple P R M base h0 A window N) (source : Site 4) (e : ChosenDirectedRunEdge data) :
    Fin 5 × (HalfOpenLatticeBox 4 × HalfOpenLatticeBox 4) :=
  (e.axis.succ, ((data.route e.axis e.active).owner e.fromIndex).translate source,
    ((data.route e.axis e.active).owner e.toIndex).translate source)

theorem chosenDirectedEdgeDescriptor_injective {P : Finset (Box 4)} {R : Box 4} {M base h0 A window N : ℕ}
    (data : WholeClassRunTuple P R M base h0 A window N) (source : Site 4) :
    Function.Injective (chosenDirectedEdgeDescriptor data source) := by
  rintro ⟨i, hi, D, E⟩ ⟨j, hj, D', E'⟩ he
  have hij : i=j := by
    apply Fin.ext
    have h := congrArg (fun z : Fin 5 × (HalfOpenLatticeBox 4 × HalfOpenLatticeBox 4) => z.1.val) he
    change i.val+1=j.val+1 at h
    omega
  cases hij
  have hproof : hi=hj := Subsingleton.elim _ _
  cases hproof
  have hD : D=D' := (data.route i hi).owner_injective
    (HalfOpenLatticeBox.translate_injective source (congrArg (fun z => z.2.1) he))
  have hE : E=E' := (data.route i hi).owner_injective
    (HalfOpenLatticeBox.translate_injective source (congrArg (fun z => z.2.2) he))
  cases hD
  cases hE
  rfl

end ContinuousRectangleTilings
