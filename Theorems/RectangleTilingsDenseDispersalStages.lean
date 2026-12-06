import Theorems.RectangleTilingsDenseDispersalPlan
import Theorems.RectangleTilingsProtectedDenseTransport
import Theorems.RectangleTilingsParticleTransportStages

/-! # Positive extraction and insertion movies for dense macro packets -/

set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section

namespace ContinuousRectangleTilings.DenseDispersalStages

open TypedParticle ParticleBoundaryStages SparseDetours SparseDetourStages DenseDispersalPlan
open scoped Classical

theorem agrees_symm {a : ℕ} {S T : Boundary a} (h : S.Agrees T) : T.Agrees S :=
  ⟨h.1.symm, fun p hp => (h.2 p (h.1.symm ▸ hp)).symm⟩

theorem agrees_trans {a : ℕ} {S T U : Boundary a} (h : S.Agrees T) (k : T.Agrees U) : S.Agrees U :=
  ⟨h.1.trans k.1, fun p hp => (h.2 p hp).trans (k.2 p (h.1 ▸ hp))⟩

theorem agrees_append {a : ℕ} {S T A : Boundary a} (h : S.Agrees T)
    (hs : Disjoint S.footprints A.footprints) (ht : Disjoint T.footprints A.footprints) :
    (S.append A hs).Agrees (T.append A ht) := by
  refine ⟨by change S.anchors ∪ A.anchors = T.anchors ∪ A.anchors; rw [h.1], ?_⟩
  intro p _
  change (if p ∈ S.anchors then S.height p else A.height p) =
    if p ∈ T.anchors then T.height p else A.height p
  by_cases hp : p ∈ S.anchors
  · have hp' : p ∈ T.anchors := h.1 ▸ hp
    rw [if_pos hp, if_pos hp']
    exact h.2 p hp
  · have hp' : p ∉ T.anchors := by rwa [← h.1]
    rw [if_neg hp, if_neg hp']

theorem phase_append_single {a M b c : ℕ} (S : Boundary a) (p : Site 2)
    (hb : Disjoint S.footprints (Boundary.single a p b).footprints)
    (hc : Disjoint S.footprints (Boundary.single a p c).footprints) (h : Nat.ModEq M b c) :
    PhaseMatched M (S.append (Boundary.single a p b) hb) (S.append (Boundary.single a p c) hc) := by
  refine ⟨rfl, ?_⟩
  intro q _
  change Nat.ModEq M (if q ∈ S.anchors then S.height q else b)
    (if q ∈ S.anchors then S.height q else c)
  split_ifs
  · exact Nat.ModEq.refl _
  · exact h

variable {sizes : Box 2} {occupied : Finset (Offset sizes)} {axis : Fin 2}

structure Geometry (C : ℕ) {p : Site 2} {a M S : ℕ} (E : PeelingOrder occupied axis)
    (K : ParkedTargets E p a M S) (base : HalfOpenLatticeBox 2) (g N B₀ : ℕ) : Prop where
  period : C ≤ M
  squareSize : C ≤ a
  gap : 6 * C ≤ g
  gap_le : g ≤ S
  isolation : isolation N M B₀ a g ≤ (S : ℤ)
  carrierMargin : ParticleParking.BoxMargin g base (macroGridBox p a sizes)
  workspaceOut : (denseOutwardWorkspace (macroGridBox p a sizes) axis a S M).upper axis + (g : ℤ) ≤ base.upper axis
  workspaceClear : ∀ i, (denseOutwardWorkspace (macroGridBox p a sizes) axis a S M).SeparatedBy
    (square a (K.anchor i)) (S : ℤ)
  parkedMargin : ∀ i, BoundaryMargin a g base (K.anchor i)
  count : occupied.card + 1 ≤ N
  sideBound : a ≤ B₀
  carrierWidth : ∀ j, (macroGridBox p a sizes).upper j - (macroGridBox p a sizes).lower j ≤ (B₀ : ℤ)
  room : ∀ j, 2 * reach N M B₀ a g + (a : ℤ) + 2 * (g : ℤ) ≤ base.upper j - base.lower j

theorem Geometry.mono {C D : ℕ} {p : Site 2} {a M S : ℕ} {E : PeelingOrder occupied axis}
    {K : ParkedTargets E p a M S} {base : HalfOpenLatticeBox 2} {g N B₀ : ℕ}
    (G : Geometry C E K base g N B₀) (h : D ≤ C) : Geometry D E K base g N B₀ :=
  { G with
    period := h.trans G.period
    squareSize := h.trans G.squareSize
    gap := (Nat.mul_le_mul_left 6 h).trans G.gap }

theorem carrier_geometry {C : ℕ} {p : Site 2} {a M S : ℕ} (E : PeelingOrder occupied axis)
    (K : ParkedTargets E p a M S) (ha : 0 < a) (height : Offset sizes → ℕ)
    {base : HalfOpenLatticeBox 2} {g N B₀ : ℕ} (G : Geometry C E K base g N B₀)
    (hM : 0 < M) (t : ℕ) :
    StageGeometry C base (parkedBoundary E K ha height t).anchors (square a) (macroGridBox p a sizes) := by
  have hbase (j : Fin 2) : (C : ℤ) ≤ base.upper j - base.lower j := by
    have hr := reach_nonneg N M B₀ a g hM
    have hc : (C : ℤ) ≤ a := by exact_mod_cast G.squareSize
    have hroom := G.room j
    have hg0 : (0 : ℤ) ≤ g := Int.natCast_nonneg _
    omega
  have hstatic := ParticleTransportStages.stationaryGeometry_of_indexed
    (parkedIndices occupied t) (parkingEmbedding E K ha) (fun i => height (E.offset i))
    (fun {_} _ {_} _ hij => parking_pairwiseDisjoint E K (Finset.mem_univ _) (Finset.mem_univ _) hij)
    G.squareSize (by have := G.gap; omega) (G.gap.trans G.gap_le) hbase G.parkedMargin K.separated
  have hCg : (C : ℤ) ≤ g := by have := G.gap; exact_mod_cast (show C ≤ g by omega)
  have hCS : 6 * (C : ℤ) ≤ S := by exact_mod_cast G.gap.trans G.gap_le
  have hb : (macroGridBox p a sizes).IsNestedIn base := by
    apply G.carrierMargin.nested
    intro j
    change p j ≤ p j + ((a * (sizes j : ℕ) : ℕ) : ℤ)
    exact le_add_of_nonneg_right (Int.natCast_nonneg _)
  have hclear (u : Site 2) (hu : u ∈ (parkedBoundary E K ha height t).anchors) :
      (macroGridBox p a sizes).SeparatedBy (square a u) (6 * (C : ℤ)) := by
    obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hu
    exact (ParticleTransportPlan.separated_symm (K.clearCarrier i)).lower_gap hCS
  refine ⟨hstatic.baseThick, ?_, hstatic.thick, ?_, ?_, ?_⟩
  · intro tag ht
    cases tag
    · exact hb
    · exact hstatic.nested _ (by simpa [holeTags] using ht)
  · intro tag ht j
    cases tag
    · right
      have hm := (G.carrierMargin j).1
      change (C : ℤ) ≤ (macroGridBox p a sizes).lower j - base.lower j
      omega
    · exact hstatic.lowerGap _ (by simpa [holeTags] using ht) j
  · intro tag ht j
    cases tag
    · right
      have hm := (G.carrierMargin j).2
      change (C : ℤ) ≤ base.upper j - (macroGridBox p a sizes).upper j
      omega
    · exact hstatic.upperGap _ (by simpa [holeTags] using ht) j
  · intro u hu v hv hne
    cases u with
    | none =>
      cases v with
      | none => exact (hne rfl).elim
      | some v => exact hclear v (by simpa [holeTags] using hv)
    | some u =>
      cases v with
      | none => exact ParticleTransportPlan.separated_symm (hclear u (by simpa [holeTags] using hu))
      | some v =>
        exact hstatic.separated u (by simpa [holeTags] using hu) v
          (by simpa [holeTags] using hv) (fun he => hne (congrArg some he))

/-- Each removal and reverse insertion is an actual stage of height
`24*M`. Its literal output boundary is phase-matched to the next
canonical pose, permitting positive rebasing joins. -/
theorem exists_dispersal_step_uniform_threshold {P : Finset (Box 3)} (hP : TwoAxisCondition P) :
    ∃ C : ℕ, 0 < C ∧ ∀ (M : ℕ+), (∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)) →
      ∀ {p : Site 2} {a S : ℕ} (E : PeelingOrder occupied axis)
        (K : ParkedTargets E p a (M : ℕ) S) (ha : 0 < a)
        (height : Offset sizes → ℕ) (base : HalfOpenLatticeBox 2) (g N B₀ : ℕ),
      Geometry C E K base g N B₀ →
      (∀ o ∈ occupied, (M : ℕ) ≤ height o ∧ height o < 2 * (M : ℕ)) →
      ∀ (start : ℤ) (t : Fin occupied.card), ∃ U V : Boundary a,
        PositiveBoundaryStage P base.finsetCells (pose E K ha height t.val) U ∅ start (24 * (M : ℕ)) ∧
        PhaseMatched (M : ℕ) U (pose E K ha height (t.val + 1)) ∧
        PositiveBoundaryStage P base.finsetCells (pose E K ha height (t.val + 1)) V ∅ start (24 * (M : ℕ)) ∧
        PhaseMatched (M : ℕ) V (pose E K ha height t.val) := by
  obtain ⟨C, hC, hmove⟩ := exists_protected_macro_parking_stage_uniform_threshold hP
  refine ⟨C, hC, ?_⟩
  intro M hM p a S E K ha height base g N B₀ G hh start t
  let foreign := parkedBoundary E K ha height t.val
  let I := remaining E (t.val + 1)
  let source := E.offset t
  let low := height source
  let high := 4 * (M : ℕ) - low
  have hsrc := selected_extreme E t
  have hlh := hh source (E.enumeration t).property
  have hsum : low + high = 4 * (M : ℕ) := by dsimp [low, high]; omega
  have hlow : C ≤ low := G.period.trans hlh.1
  have hhigh : C ≤ high := by dsimp [high]; have := G.period; omega
  have hforeign : foreign.Fits base.finsetCells (4 * (M : ℕ)) := by
    apply Boundary.ofIndexed_fits
    intro i _
    refine ⟨by have := hh (E.offset i) (E.enumeration i).property; omega, ?_⟩
    intro u hu
    apply (base.mem_finsetCells_iff u).mpr
    intro j
    have hm := G.parkedMargin i j
    have hu' := ((square a (K.anchor i)).mem_finsetCells_iff u).mp hu j
    change K.anchor i j ≤ u j ∧ u j < K.anchor i j + (a : ℤ) at hu'
    constructor <;> omega
  have hcount : (holeTags foreign.anchors).card ≤ N := by
    have hcard : foreign.anchors.card ≤ occupied.card := by
      change ((parkedIndices occupied t.val).map (parkingEmbedding E K ha)).card ≤ occupied.card
      rw [Finset.card_map, parkedIndices_card _ (by omega)]
      exact t.isLt.le
    simpa only [holeTags, Finset.card_cons, Finset.card_map] using
      (show foreign.anchors.card + 1 ≤ N by have := G.count; omega)
  have hprotected (u : Site 2) (hu : u ∈ foreign.anchors) :
      (denseOutwardWorkspace (macroGridBox p a sizes) axis a S (M : ℕ)).SeparatedBy (square a u) (S : ℤ) := by
    obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hu
    exact G.workspaceClear i
  have hparkclear (tag : Option (Site 2)) (htag : tag ∈ holeTags foreign.anchors) :
      (square a (K.anchor t)).SeparatedBy (taggedHole (macroGridBox p a sizes) (square a) tag) (S : ℤ) := by
    cases tag with
    | none => exact K.clearCarrier t
    | some u =>
      have hu : u ∈ foreign.anchors := by simpa [holeTags] using htag
      obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hu
      have hit := (Finset.mem_filter.mp hi).2
      exact K.separated t i (fun he => by subst i; omega)
  obtain ⟨hf, hi, ho, hforward, hreverse⟩ := hmove (M : ℕ) hM base a ha foreign p sizes axis I source height
    g S N B₀ low high start (K.anchor t) G.period G.squareSize hlow hhigh
    (by rw [hsum]; exact dvd_mul_left _ _) G.gap G.gap_le G.isolation
    (carrier_geometry E K ha height G M.pos t.val) G.workspaceOut
    (fun j _ => G.carrierMargin j) hprotected hsrc.2.1 hsrc.2.2
    (by simpa only [hsum] using hforeign)
    (fun o ho => by have := hh o (remaining_subset E _ ho); omega) hcount G.sideBound G.carrierWidth
    (G.parkedMargin t) (fun j => (K.residue t j).symm) G.room hparkclear
  have htotal : 4 * (M : ℕ) + 5 * (4 * (M : ℕ)) = 24 * (M : ℕ) := by omega
  have htotal' : 5 * (4 * (M : ℕ)) + 4 * (M : ℕ) = 24 * (M : ℕ) := by omega
  simp only [hsum, htotal, htotal'] at hforward hreverse
  let dense := Boundary.macroSubset p a ha sizes I height
  let context := foreign.append dense hf
  obtain ⟨hc, hcontext⟩ := stable_agrees_parked_dense E K ha height t
  have hcontext' : (stable E K ha height t).Agrees context := hcontext
  obtain ⟨hOld, hNew, hbefore, hafter⟩ := step_context_agrees E K ha height t
  have hbefore' : (context.append (Boundary.single a (denseAnchor E p a t) low) hi).Agrees
      (pose E K ha height t.val) :=
    agrees_trans (agrees_append (agrees_symm hcontext') hi hOld) hbefore
  have hafter' : (context.append (Boundary.single a (K.anchor t) low) ho).Agrees
      (pose E K ha height (t.val + 1)) :=
    agrees_trans (agrees_append (A := Boundary.single a (K.anchor t) low) (agrees_symm hcontext') ho hNew) hafter
  have hemit : 5 * (4 * (M : ℕ)) - high = 16 * (M : ℕ) + low := by dsimp [high]; omega
  have hmod : Nat.ModEq (M : ℕ) (5 * (4 * (M : ℕ)) - high) low := by
    rw [hemit]
    change (16 * (M : ℕ) + low) % (M : ℕ) = low % (M : ℕ)
    simp [Nat.add_mod]
  let U := (context.append (Boundary.single a (K.anchor t) (5 * (4 * (M : ℕ)) - high)) ho).shiftHeight (4 * (M : ℕ))
  let V := (context.append (Boundary.single a (denseAnchor E p a t) low) hi).shiftHeight (5 * (4 * (M : ℕ)))
  refine ⟨U, V, ?_, ?_, ?_, ?_⟩
  · exact ParticleTransportStages.PositiveBoundaryStage.of_agrees hforward hbefore'
      ⟨rfl, fun _ _ => rfl⟩
  · exact ((phase_append_single (b := 5 * (4 * (M : ℕ)) - high) (c := low) context (K.anchor t) ho ho hmod).shiftHeight_left
      (dvd_mul_left _ _)).trans (hafter'.phaseMatched _)
  · exact ParticleTransportStages.PositiveBoundaryStage.of_agrees hreverse hafter'
      ⟨rfl, fun _ _ => rfl⟩
  · exact (hbefore'.phaseMatched _).shiftHeight_left (dvd_mul_of_dvd_right (dvd_mul_left (M : ℕ) 4) 5)

/-- Positive joins rebase every internal literal boundary to the next
canonical boundary; this fills, rather than discards, the internal cuts. -/
theorem exists_rebased_movie_uniform_threshold {P : Finset (Box 3)} (hP : TwoAxisCondition P) :
    ∃ C : ℕ, ∀ (M : ℕ), (∀ R ∈ P, ∀ j, (R j : ℕ) ∣ M) →
      ∀ (a : ℕ) (base : Finset (Site 2)) (start : ℤ) (H : ℕ)
        (inputs : ℕ → Boundary a) (n : ℕ), C ≤ a → M ∣ H → 0 < n →
        (∀ j < n, ∃ U : Boundary a,
          PositiveBoundaryStage P base (inputs j) U ∅ (start + ((j * H : ℕ) : ℤ)) H ∧
          PhaseMatched M U (inputs (j + 1))) →
        ∃ U : Boundary a, PositiveBoundaryStage P base (inputs 0) U ∅ start (n * H) ∧
          PhaseMatched M U (inputs n) := by
  obtain ⟨C, hchain⟩ := exists_positive_boundary_chain_uniform_threshold hP
  refine ⟨C, ?_⟩
  intro M hM a base start H inputs n hCa hMH hn hex
  have hall (j : ℕ) : ∃ U : Boundary a, j < n →
      PositiveBoundaryStage P base (inputs j) U ∅ (start + ((j * H : ℕ) : ℤ)) H ∧
      PhaseMatched M U (inputs (j + 1)) := by
    by_cases hj : j < n
    · obtain ⟨U, hstage, hphase⟩ := hex j hj
      exact ⟨U, fun _ => ⟨hstage, hphase⟩⟩
    · exact ⟨inputs (j + 1), fun h => (hj h).elim⟩
  choose outputs hout using hall
  have hresult := hchain M hM a base start (fun _ => H) inputs outputs (fun _ => ∅) hCa n hn
    (fun _ _ => hMH)
    (fun j hj => by simpa only [ParticleTransportStages.stageOffset_constant] using (hout j hj).1)
    (fun j hj => (hout j (by omega)).2)
  have hempty : (Finset.range n).biUnion (fun _ => (∅ : Finset (Site 3))) = ∅ := by ext u; simp
  rw [hempty, ParticleTransportStages.stageOffset_constant, ParticleTransportStages.stageOffset_constant] at hresult
  refine ⟨_, hresult, ?_⟩
  have hphase := (hout (n - 1) (by omega)).2
  have hn' : n - 1 + 1 = n := by omega
  rw [hn'] at hphase
  exact hphase.shiftHeight_left (dvd_mul_of_dvd_right hMH (n - 1))

/-- The entire extraction movie and its reverse insertion movie are
actual positive stages, with total height `occupied.card * (24*M)`. -/
theorem exists_dispersal_movies_uniform_threshold {P : Finset (Box 3)} (hP : TwoAxisCondition P) :
    ∃ C : ℕ, 0 < C ∧ ∀ (M : ℕ+), (∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)) →
      ∀ {p : Site 2} {a S : ℕ} (E : PeelingOrder occupied axis)
        (K : ParkedTargets E p a (M : ℕ) S) (ha : 0 < a)
        (height : Offset sizes → ℕ) (base : HalfOpenLatticeBox 2) (g N B₀ : ℕ),
      Geometry C E K base g N B₀ →
      (∀ o ∈ occupied, (M : ℕ) ≤ height o ∧ height o < 2 * (M : ℕ)) →
      0 < occupied.card → ∀ start : ℤ, ∃ U V : Boundary a,
        PositiveBoundaryStage P base.finsetCells (pose E K ha height 0) U ∅ start
          (occupied.card * (24 * (M : ℕ))) ∧
        PhaseMatched (M : ℕ) U (pose E K ha height occupied.card) ∧
        PositiveBoundaryStage P base.finsetCells (pose E K ha height occupied.card) V ∅ start
          (occupied.card * (24 * (M : ℕ))) ∧
        PhaseMatched (M : ℕ) V (pose E K ha height 0) := by
  obtain ⟨Cm, hCm, hmove⟩ := exists_dispersal_step_uniform_threshold (occupied := occupied) (axis := axis) hP
  obtain ⟨Cj, hjoin⟩ := exists_rebased_movie_uniform_threshold hP
  refine ⟨max Cm Cj, hCm.trans_le (Nat.le_max_left _ _), ?_⟩
  intro M hM p a S E K ha height base g N B₀ G hh hn start
  have Gm := G.mono (Nat.le_max_left Cm Cj)
  have hja : Cj ≤ a := (Nat.le_max_right _ _).trans G.squareSize
  have hf (j : ℕ) (hj : j < occupied.card) : ∃ U : Boundary a,
      PositiveBoundaryStage P base.finsetCells (pose E K ha height j) U ∅
        (start + ((j * (24 * (M : ℕ)) : ℕ) : ℤ)) (24 * (M : ℕ)) ∧
      PhaseMatched (M : ℕ) U (pose E K ha height (j + 1)) := by
    obtain ⟨U, V, hstage, hphase, _, _⟩ := hmove M hM E K ha height base g N B₀ Gm hh
      (start + ((j * (24 * (M : ℕ)) : ℕ) : ℤ)) ⟨j, hj⟩
    exact ⟨U, hstage, hphase⟩
  have hr (j : ℕ) (hj : j < occupied.card) : ∃ V : Boundary a,
      PositiveBoundaryStage P base.finsetCells (pose E K ha height (occupied.card - j)) V ∅
        (start + ((j * (24 * (M : ℕ)) : ℕ) : ℤ)) (24 * (M : ℕ)) ∧
      PhaseMatched (M : ℕ) V (pose E K ha height (occupied.card - (j + 1))) := by
    let s := reverseIndex occupied ⟨j, hj⟩
    obtain ⟨U, V, _, _, hstage, hphase⟩ := hmove M hM E K ha height base g N B₀ Gm hh
      (start + ((j * (24 * (M : ℕ)) : ℕ) : ℤ)) s
    have hs : s.val + 1 = occupied.card - j := by dsimp [s, reverseIndex]; omega
    exact ⟨V, hs ▸ hstage, hphase⟩
  obtain ⟨U, hU, hpU⟩ := hjoin (M : ℕ) hM a base.finsetCells start (24 * (M : ℕ))
    (fun j => pose E K ha height j) occupied.card hja (dvd_mul_left _ _) hn hf
  obtain ⟨V, hV, hpV⟩ := hjoin (M : ℕ) hM a base.finsetCells start (24 * (M : ℕ))
    (fun j => pose E K ha height (occupied.card - j)) occupied.card hja (dvd_mul_left _ _) hn hr
  exact ⟨U, V, hU, hpU, by simpa only [Nat.sub_zero] using hV, by simpa only [Nat.sub_self] using hpV⟩

/-- Physical endpoint form: the dense side is the existing literal
macro-subset boundary and the sparse side is the full parked boundary. -/
theorem exists_dense_boundary_movies_uniform_threshold {P : Finset (Box 3)} (hP : TwoAxisCondition P) :
    ∃ C : ℕ, 0 < C ∧ ∀ (M : ℕ+), (∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)) →
      ∀ {p : Site 2} {a S : ℕ} (E : PeelingOrder occupied axis)
        (K : ParkedTargets E p a (M : ℕ) S) (ha : 0 < a)
        (height : Offset sizes → ℕ) (base : HalfOpenLatticeBox 2) (g N B₀ : ℕ),
      Geometry C E K base g N B₀ →
      (∀ o ∈ occupied, (M : ℕ) ≤ height o ∧ height o < 2 * (M : ℕ)) →
      0 < occupied.card → ∀ start : ℤ, ∃ U V : Boundary a,
        PositiveBoundaryStage P base.finsetCells (Boundary.macroSubset p a ha sizes occupied height) U ∅ start
          (occupied.card * (24 * (M : ℕ))) ∧
        PhaseMatched (M : ℕ) U (parkedBoundary E K ha height occupied.card) ∧
        PositiveBoundaryStage P base.finsetCells (parkedBoundary E K ha height occupied.card) V ∅ start
          (occupied.card * (24 * (M : ℕ))) ∧
        PhaseMatched (M : ℕ) V (Boundary.macroSubset p a ha sizes occupied height) := by
  obtain ⟨C, hC, hmovie⟩ := exists_dispersal_movies_uniform_threshold (occupied := occupied) (axis := axis) hP
  refine ⟨C, hC, ?_⟩
  intro M hM p a S E K ha height base g N B₀ G hh hn start
  obtain ⟨U, V, hU, hpU, hV, hpV⟩ := hmovie M hM E K ha height base g N B₀ G hh hn start
  have hdense := pose_start_agrees_dense E K ha height
  have hpark := pose_finish_agrees_parked E K ha height
  exact ⟨U, V, ParticleTransportStages.PositiveBoundaryStage.of_agrees hU hdense ⟨rfl, fun _ _ => rfl⟩,
    hpU.trans (hpark.phaseMatched _),
    ParticleTransportStages.PositiveBoundaryStage.of_agrees hV hpark ⟨rfl, fun _ _ => rfl⟩,
    hpV.trans (hdense.phaseMatched _)⟩

end ContinuousRectangleTilings.DenseDispersalStages
