import Theorems.RectangleTilingsCarrierContactEscape
import Theorems.RectangleTilingsBottomCarrierTransfer

/-! Complete contact-aware carrier movies with literal endpoints. -/
set_option autoImplicit false
set_option maxHeartbeats 2500000
noncomputable section

namespace ContinuousRectangleTilings.ContactCarrierTransfer
open TypedParticle ParticleBoundaryStages ParticleRestGaps SparseDetours SparseDetourStages
open DenseDispersalPlan DenseDispersalStages RealizedParticleReplacement MultiDenseTransferChain
open scoped Classical

variable {sizes : Box 2} {occupied : Finset (Offset sizes)}

structure Geometry (C : ℕ) {p : Site 2} {a M S : ℕ} (E : PeelingOrder occupied (0 : Fin 2))
    (K : ParkedTargets E p a M S) (base : HalfOpenLatticeBox 2) (g N B₀ : ℕ) : Prop where
  period : C ≤ M
  squareSize : C ≤ a
  gap : 6 * C ≤ g
  gap_le : g ≤ S
  isolation : SparseDetours.isolation N M B₀ a g ≤ (S : ℤ)
  carrierContact : AmbientContact C base (macroGridBox p a sizes)
  workspaceOut : ∀ j, (cornerEscapeWorkspace (macroGridBox p a sizes) a M g S).upper j + (g : ℤ) ≤ base.upper j
  workspaceClear : ∀ i, (cornerEscapeWorkspace (macroGridBox p a sizes) a M g S).SeparatedBy (square a (K.anchor i)) (S : ℤ)
  parkedMargin : ∀ i, BoundaryMargin a g base (K.anchor i)
  count : occupied.card + 1 ≤ N
  sideBound : a ≤ B₀
  carrierWidth : ∀ j, (macroGridBox p a sizes).upper j - (macroGridBox p a sizes).lower j ≤ (B₀ : ℤ)
  room : ∀ j, 2 * reach N M B₀ a g + (a : ℤ) + 2 * (g : ℤ) ≤ base.upper j - base.lower j

theorem Geometry.mono {c C : ℕ} {p : Site 2} {a M S : ℕ} {E : PeelingOrder occupied (0 : Fin 2)}
    {K : ParkedTargets E p a M S} {base : HalfOpenLatticeBox 2} {g N B₀ : ℕ}
    (G : Geometry C E K base g N B₀) (hc : c ≤ C) : Geometry c E K base g N B₀ := by
  have hc' : (c : ℤ) ≤ C := by exact_mod_cast hc
  exact { G with
    period := hc.trans G.period
    squareSize := hc.trans G.squareSize
    gap := (Nat.mul_le_mul_left 6 hc).trans G.gap
    carrierContact := ⟨G.carrierContact.nested,
      fun j => (G.carrierContact.lowerGap j).imp id hc'.trans,
      fun j => (G.carrierContact.upperGap j).imp id hc'.trans⟩ }

theorem carrier_geometry {C : ℕ} {p : Site 2} {a M S : ℕ} (E : PeelingOrder occupied (0 : Fin 2))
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
  have hCS : 6 * (C : ℤ) ≤ S := by exact_mod_cast G.gap.trans G.gap_le
  have hclear (u : Site 2) (hu : u ∈ (parkedBoundary E K ha height t).anchors) :
      (macroGridBox p a sizes).SeparatedBy (square a u) (6 * (C : ℤ)) := by
    obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hu
    exact (ParticleTransportPlan.separated_symm (K.clearCarrier i)).lower_gap hCS
  refine ⟨hbase, ?_, hstatic.thick, ?_, ?_, ?_⟩
  · intro tag ht
    cases tag with
    | none => exact G.carrierContact.nested
    | some i => exact hstatic.nested i (by simpa [holeTags] using ht)
  · intro tag ht j
    cases tag with
    | none => exact G.carrierContact.lowerGap j
    | some i => exact hstatic.lowerGap i (by simpa [holeTags] using ht) j
  · intro tag ht j
    cases tag with
    | none => exact G.carrierContact.upperGap j
    | some i => exact hstatic.upperGap i (by simpa [holeTags] using ht) j
  · intro u hu v hv hne
    cases u with
    | none =>
      cases v with
      | none => exact (hne rfl).elim
      | some v => exact hclear v (by simpa [holeTags] using hv)
    | some u =>
      cases v with
      | none => exact ParticleTransportPlan.separated_symm (hclear u (by simpa [holeTags] using hu))
      | some v => exact hstatic.separated u (by simpa [holeTags] using hu) v (by simpa [holeTags] using hv) (fun he => hne (congrArg some he))


theorem exists_contact_dispersal_step_uniform_threshold {P : Finset (Box 3)} (hP : TwoAxisCondition P) :
    ∃ C : ℕ, 0 < C ∧ ∀ (M : ℕ+), (∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)) →
      ∀ {sizes : Box 2} {occupied : Finset (Offset sizes)} {p : Site 2} {a S : ℕ} (E : PeelingOrder occupied (0 : Fin 2))
        (K : ParkedTargets E p a (M : ℕ) S) (ha : 0 < a)
        (height : Offset sizes → ℕ) (base : HalfOpenLatticeBox 2) (g N B₀ : ℕ),
      Geometry C E K base g N B₀ →
      (∀ o ∈ occupied, (M : ℕ) ≤ height o ∧ height o < 2 * (M : ℕ)) →
      ∀ (start : ℤ) (t : Fin occupied.card), ∃ U V : Boundary a,
        PositiveBoundaryStage P base.finsetCells (pose E K ha height t.val) U ∅ start (28 * (M : ℕ)) ∧
        PhaseMatched (M : ℕ) U (pose E K ha height (t.val + 1)) ∧
        PositiveBoundaryStage P base.finsetCells (pose E K ha height (t.val + 1)) V ∅ start (28 * (M : ℕ)) ∧
        PhaseMatched (M : ℕ) V (pose E K ha height t.val) := by
  obtain ⟨C, hC, hmove⟩ := exists_contactToParking_uniform_threshold hP
  refine ⟨C, hC, ?_⟩
  intro M hM sizes occupied p a S E K ha height base g N B₀ G hh start t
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
      (cornerEscapeWorkspace (macroGridBox p a sizes) a (M : ℕ) g S).SeparatedBy (square a u) (S : ℤ) := by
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
  obtain ⟨hf, hi, ho, hstage⟩ := hmove (M : ℕ) hM base a ha foreign p sizes I source height
    g S N B₀ low high (K.anchor t) G.period G.squareSize hlow hhigh
    (by rw [hsum]; exact dvd_mul_left _ _) G.gap G.gap_le
    (carrier_geometry E K ha height G M.pos t.val) G.workspaceOut hprotected hsrc.2.1 hsrc.2.2
    (by simpa only [hsum] using hforeign)
    (fun o ho => by have := hh o (remaining_subset E _ ho); omega) hcount G.sideBound G.carrierWidth G.isolation
    (G.parkedMargin t) (fun j => (K.residue t j).symm) G.room
    (fun tag ht => (hparkclear tag ht).lower_gap G.isolation)
  obtain ⟨hforward, hreverse⟩ := hstage start
  have htotal : (4 * (M : ℕ) + 4 * (M : ℕ)) + 5 * (4 * (M : ℕ)) = 28 * (M : ℕ) := by omega
  have htotal' : 5 * (4 * (M : ℕ)) + (4 * (M : ℕ) + 4 * (M : ℕ)) = 28 * (M : ℕ) := by omega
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
  let U := (context.append (Boundary.single a (K.anchor t) (5 * (4 * (M : ℕ)) - high)) ho).shiftHeight (4 * (M : ℕ) + 4 * (M : ℕ))
  let V := ((context.append (Boundary.single a (denseAnchor E p a t) low) hi).shiftHeight (4 * (M : ℕ))).shiftHeight (5 * (4 * (M : ℕ)))
  refine ⟨U, V, ?_, ?_, ?_, ?_⟩
  · exact ParticleTransportStages.PositiveBoundaryStage.of_agrees hforward hbefore'
      ⟨rfl, fun _ _ => rfl⟩
  · exact ((phase_append_single (b := 5 * (4 * (M : ℕ)) - high) (c := low) context (K.anchor t) ho ho hmod).shiftHeight_left
      (dvd_add (dvd_mul_left _ _) (dvd_mul_left _ _))).trans (hafter'.phaseMatched _)
  · exact ParticleTransportStages.PositiveBoundaryStage.of_agrees hreverse hafter'
      ⟨rfl, fun _ _ => rfl⟩
  · exact ((hbefore'.phaseMatched _).shiftHeight_left (dvd_mul_left (M : ℕ) 4)).shiftHeight_left (dvd_mul_of_dvd_right (dvd_mul_left (M : ℕ) 4) 5)


theorem exists_contact_dispersal_movies_uniform_threshold {P : Finset (Box 3)} (hP : TwoAxisCondition P) :
    ∃ C : ℕ, 0 < C ∧ ∀ (M : ℕ+), (∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)) →
      ∀ {sizes : Box 2} {occupied : Finset (Offset sizes)} {p : Site 2} {a S : ℕ} (E : PeelingOrder occupied (0 : Fin 2))
        (K : ParkedTargets E p a (M : ℕ) S) (ha : 0 < a)
        (height : Offset sizes → ℕ) (base : HalfOpenLatticeBox 2) (g N B₀ : ℕ),
      Geometry C E K base g N B₀ →
      (∀ o ∈ occupied, (M : ℕ) ≤ height o ∧ height o < 2 * (M : ℕ)) →
      0 < occupied.card → ∀ start : ℤ, ∃ U V : Boundary a,
        PositiveBoundaryStage P base.finsetCells (pose E K ha height 0) U ∅ start
          (occupied.card * (28 * (M : ℕ))) ∧
        PhaseMatched (M : ℕ) U (pose E K ha height occupied.card) ∧
        PositiveBoundaryStage P base.finsetCells (pose E K ha height occupied.card) V ∅ start
          (occupied.card * (28 * (M : ℕ))) ∧
        PhaseMatched (M : ℕ) V (pose E K ha height 0) := by
  obtain ⟨Cm, hCm, hmove⟩ := exists_contact_dispersal_step_uniform_threshold hP
  obtain ⟨Cj, hjoin⟩ := exists_rebased_movie_uniform_threshold hP
  refine ⟨max Cm Cj, hCm.trans_le (Nat.le_max_left _ _), ?_⟩
  intro M hM sizes occupied p a S E K ha height base g N B₀ G hh hn start
  have Gm := G.mono (Nat.le_max_left Cm Cj)
  have hja : Cj ≤ a := (Nat.le_max_right _ _).trans G.squareSize
  have hf (j : ℕ) (hj : j < occupied.card) : ∃ U : Boundary a,
      PositiveBoundaryStage P base.finsetCells (pose E K ha height j) U ∅
        (start + ((j * (28 * (M : ℕ)) : ℕ) : ℤ)) (28 * (M : ℕ)) ∧
      PhaseMatched (M : ℕ) U (pose E K ha height (j + 1)) := by
    obtain ⟨U, V, hstage, hphase, _, _⟩ := hmove M hM E K ha height base g N B₀ Gm hh
      (start + ((j * (28 * (M : ℕ)) : ℕ) : ℤ)) ⟨j, hj⟩
    exact ⟨U, hstage, hphase⟩
  have hr (j : ℕ) (hj : j < occupied.card) : ∃ V : Boundary a,
      PositiveBoundaryStage P base.finsetCells (pose E K ha height (occupied.card - j)) V ∅
        (start + ((j * (28 * (M : ℕ)) : ℕ) : ℤ)) (28 * (M : ℕ)) ∧
      PhaseMatched (M : ℕ) V (pose E K ha height (occupied.card - (j + 1))) := by
    let s := reverseIndex occupied ⟨j, hj⟩
    obtain ⟨U, V, _, _, hstage, hphase⟩ := hmove M hM E K ha height base g N B₀ Gm hh
      (start + ((j * (28 * (M : ℕ)) : ℕ) : ℤ)) s
    have hs : s.val + 1 = occupied.card - j := by dsimp [s, reverseIndex]; omega
    exact ⟨V, hs ▸ hstage, hphase⟩
  obtain ⟨U, hU, hpU⟩ := hjoin (M : ℕ) hM a base.finsetCells start (28 * (M : ℕ))
    (fun j => pose E K ha height j) occupied.card hja (dvd_mul_left _ _) hn hf
  obtain ⟨V, hV, hpV⟩ := hjoin (M : ℕ) hM a base.finsetCells start (28 * (M : ℕ))
    (fun j => pose E K ha height (occupied.card - j)) occupied.card hja (dvd_mul_left _ _) hn hr
  exact ⟨U, V, hU, hpU, by simpa only [Nat.sub_zero] using hV, by simpa only [Nat.sub_self] using hpV⟩

/-- Physical endpoint form: the dense side is the existing literal
macro-subset boundary and the sparse side is the full parked boundary. -/
theorem exists_dense_boundary_movies_uniform_threshold {P : Finset (Box 3)} (hP : TwoAxisCondition P) :
    ∃ C : ℕ, 0 < C ∧ ∀ (M : ℕ+), (∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)) →
      ∀ {sizes : Box 2} {occupied : Finset (Offset sizes)} {p : Site 2} {a S : ℕ} (E : PeelingOrder occupied (0 : Fin 2))
        (K : ParkedTargets E p a (M : ℕ) S) (ha : 0 < a)
        (height : Offset sizes → ℕ) (base : HalfOpenLatticeBox 2) (g N B₀ : ℕ),
      Geometry C E K base g N B₀ →
      (∀ o ∈ occupied, (M : ℕ) ≤ height o ∧ height o < 2 * (M : ℕ)) →
      0 < occupied.card → ∀ start : ℤ, ∃ U V : Boundary a,
        PositiveBoundaryStage P base.finsetCells (Boundary.macroSubset p a ha sizes occupied height) U ∅ start
          (occupied.card * (28 * (M : ℕ))) ∧
        PhaseMatched (M : ℕ) U (parkedBoundary E K ha height occupied.card) ∧
        PositiveBoundaryStage P base.finsetCells (parkedBoundary E K ha height occupied.card) V ∅ start
          (occupied.card * (28 * (M : ℕ))) ∧
        PhaseMatched (M : ℕ) V (Boundary.macroSubset p a ha sizes occupied height) := by
  obtain ⟨C, hC, hmovie⟩ := exists_contact_dispersal_movies_uniform_threshold hP
  refine ⟨C, hC, ?_⟩
  intro M hM sizes occupied p a S E K ha height base g N B₀ G hh hn start
  obtain ⟨U, V, hU, hpU, hV, hpV⟩ := hmovie M hM E K ha height base g N B₀ G hh hn start
  have hdense := pose_start_agrees_dense E K ha height
  have hpark := pose_finish_agrees_parked E K ha height
  exact ⟨U, V, ParticleTransportStages.PositiveBoundaryStage.of_agrees hU hdense ⟨rfl, fun _ _ => rfl⟩,
    hpU.trans (hpark.phaseMatched _),
    ParticleTransportStages.PositiveBoundaryStage.of_agrees hV hpark ⟨rfl, fun _ _ => rfl⟩,
    hpV.trans (hdense.phaseMatched _)⟩


/-- The complete contact-aware movie packaged in the same transfer
interface used by the finite multi-carrier chain. -/
theorem exists_transfer_uniform_threshold {P : Finset (Box 3)} (hP : TwoAxisCondition P) :
    ∃ C : ℕ, 0 < C ∧ ∀ (M : ℕ+), (∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)) →
      ∀ {sizes : Box 2} {occupied : Finset (Offset sizes)} {p : Site 2} {a S : ℕ}
      (E : PeelingOrder occupied (0 : Fin 2)) (K : ParkedTargets E p a (M : ℕ) S)
      (ha : 0 < a) (height : Offset sizes → ℕ) (base : HalfOpenLatticeBox 2) (g N B₀ : ℕ),
      Geometry C E K base g N B₀ →
      (∀ o ∈ occupied, (M : ℕ) ≤ height o ∧ height o < 2 * (M : ℕ)) → 0 < occupied.card →
      ∃ T : BoundaryTransfer P M (a := a) base.finsetCells,
        T.dense.Agrees (Boundary.macroSubset p a ha sizes occupied height) ∧
        T.sparse.Agrees (parkedBoundary E K ha height occupied.card) ∧
        T.duration = occupied.card * (28 * (M : ℕ)) := by
  obtain ⟨C, hC, hmovies⟩ := exists_contact_dispersal_movies_uniform_threshold hP
  refine ⟨C, hC, ?_⟩
  intro M hM sizes occupied p a S E K ha height base g N B₀ G hh hn
  let T : BoundaryTransfer P M (a := a) base.finsetCells :=
    { dense := pose E K ha height 0
      sparse := pose E K ha height occupied.card
      duration := occupied.card * (28 * (M : ℕ))
      period := dvd_mul_of_dvd_right (dvd_mul_left (M : ℕ) 28) occupied.card
      gather := by
        intro start
        obtain ⟨U, V, _, _, hV, hpV⟩ := hmovies M hM E K ha height base g N B₀ G hh hn start
        exact ⟨V, hV, hpV⟩
      disperse := by
        intro start
        obtain ⟨U, V, hU, hpU, _, _⟩ := hmovies M hM E K ha height base g N B₀ G hh hn start
        exact ⟨U, hU, hpU⟩
      inventory := pose_inventory_preserved E M K ha height 0 occupied.card }
  exact ⟨T, pose_start_agrees_dense E K ha height, pose_finish_agrees_parked E K ha height, rfl⟩

theorem carrier_nested_cornerWorkspace (p : Site 2) (a M g S : ℕ) (sizes : Box 2) :
    (macroGridBox p a sizes).IsNestedIn (cornerEscapeWorkspace (macroGridBox p a sizes) a M g S) := by
  intro j
  have horder : (macroGridBox p a sizes).lower j ≤ (macroGridBox p a sizes).upper j := by
    change p j ≤ p j + ((a * (sizes j : ℕ) : ℕ) : ℤ)
    exact le_add_of_nonneg_right (Int.natCast_nonneg _)
  refine ⟨le_rfl, horder, ?_⟩
  fin_cases j <;> dsimp [cornerEscapeWorkspace] <;> omega

/-- Construct parking outside the contact-aware escape workspace, at
the unchanged carrier anchor. The carrier may touch lower ambient faces. -/
theorem exists_geometry {p : Site 2} {a M S C : ℕ}
    (E : PeelingOrder occupied (0 : Fin 2)) (base : HalfOpenLatticeBox 2)
    (g P T₀ B₀ : ℕ) (ha : 0 < a) (hM : 0 < M)
    (hCM : C ≤ M) (hCa : C ≤ a) (hg : 6 * C ≤ g) (hgS : g ≤ S)
    (hIso : isolation (P + 1) M B₀ a g ≤ (S : ℤ)) (hP : occupied.card ≤ P)
    (haT : a ≤ T₀) (haB : a ≤ B₀)
    (hQWidth : ∀ j, (cornerEscapeWorkspace (macroGridBox p a sizes) a M g S).upper j -
      (cornerEscapeWorkspace (macroGridBox p a sizes) a M g S).lower j ≤ (T₀ : ℤ))
    (hB : ∀ j, a * (sizes j : ℕ) ≤ B₀)
    (hCarrier : AmbientContact C base (macroGridBox p a sizes))
    (hOut : ∀ j, (cornerEscapeWorkspace (macroGridBox p a sizes) a M g S).upper j + (g : ℤ) ≤ base.upper j)
    (hbase : ∀ j, (BottomCarrierTransfer.workWidth P T₀ M S g B₀ a : ℤ) ≤ base.upper j - base.lower j) :
    ∃ K : ParkedTargets E p a M S, Geometry C E K base g (P + 1) B₀ := by
  let Q := cornerEscapeWorkspace (macroGridBox p a sizes) a M g S
  have hcut : (ParticleParking.threshold 1 P T₀ M S : ℤ) ≤ BottomCarrierTransfer.workWidth P T₀ M S g B₀ a := by
    exact_mod_cast Nat.le_max_left (ParticleParking.threshold 1 P T₀ M S)
      ((2 * reach (P + 1) M B₀ a g + (a : ℤ) + 2 * (g : ℤ)).toNat)
  have hroom (j : Fin 2) : 2 * reach (P + 1) M B₀ a g + (a : ℤ) + 2 * (g : ℤ) ≤ base.upper j - base.lower j := by
    have hn : (2 * reach (P + 1) M B₀ a g + (a : ℤ) + 2 * (g : ℤ)).toNat ≤
        BottomCarrierTransfer.workWidth P T₀ M S g B₀ a := Nat.le_max_right _ _
    have hn' : ((2 * reach (P + 1) M B₀ a g + (a : ℤ) + 2 * (g : ℤ)).toNat : ℤ) ≤
        BottomCarrierTransfer.workWidth P T₀ M S g B₀ a := by exact_mod_cast hn
    exact (Int.self_le_toNat _).trans (hn'.trans (hbase j))
  obtain ⟨park, hres, hmp, _, hclear, hsep⟩ := ParticleParking.exists_simultaneous_residue_parking base
    (Finset.univ : Finset (Fin 1)) (fun _ => Q) (Finset.univ : Finset (Fin occupied.card))
    (fun _ _ => a) (denseAnchor E p a) 1 P T₀ M S hM (by simp) (by simpa using hP)
    (fun _ _ j => hQWidth j) (fun _ _ _ => haT) (fun j => hcut.trans (hbase j))
  let K : ParkedTargets E p a M S := ParkedTargets.of_protected E p a M S Q
    (carrier_nested_cornerWorkspace p a M g S sizes) park
    (fun i j hij => hsep i (Finset.mem_univ _) j (Finset.mem_univ _) hij)
    (fun i => hclear i (Finset.mem_univ _) 0 (Finset.mem_univ _))
    (fun i j => hres i (Finset.mem_univ _) j)
  have hgS' : (g : ℤ) ≤ S := by exact_mod_cast hgS
  refine ⟨K, hCM, hCa, hg, hgS, hIso, hCarrier, hOut, ?_, ?_, by omega, haB, ?_, hroom⟩
  · intro i
    exact ParticleTransportPlan.separated_symm (hclear i (Finset.mem_univ _) 0 (Finset.mem_univ _))
  · intro i j
    have h := hmp i (Finset.mem_univ _) j
    change base.lower j + (S : ℤ) ≤ park i j ∧ park i j + (a : ℤ) + S ≤ base.upper j at h
    change base.lower j + (g : ℤ) ≤ park i j ∧ park i j + (a : ℤ) + g ≤ base.upper j
    constructor <;> omega
  · intro j
    change p j + ((a * (sizes j : ℕ) : ℕ) : ℤ) - p j ≤ (B₀ : ℤ)
    have h : ((a * (sizes j : ℕ) : ℕ) : ℤ) ≤ B₀ := by exact_mod_cast hB j
    omega

/-- A concrete lower-corner work square and its complete positive
transfer, with no supplied parking or movie certificate. -/
theorem exists_allocated_transfer_uniform_threshold {P : Finset (Box 3)} (hP : TwoAxisCondition P) :
    ∃ C : ℕ, 0 < C ∧ ∀ (M : ℕ+), (∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)) →
      ∀ {sizes : Box 2} {occupied : Finset (Offset sizes)}
      (E : PeelingOrder occupied (0 : Fin 2)) (p : Site 2) (a g S B T₀ B₀ : ℕ) (ha : 0 < a)
      (height : Offset sizes → ℕ), C ≤ (M : ℕ) → C ≤ a → 6 * C ≤ g → g ≤ S →
      isolation (B + 1) (M : ℕ) B₀ a g ≤ (S : ℤ) → occupied.card ≤ B → a ≤ T₀ → a ≤ B₀ →
      (∀ j, (cornerEscapeWorkspace (macroGridBox p a sizes) a (M : ℕ) g S).upper j -
        (cornerEscapeWorkspace (macroGridBox p a sizes) a (M : ℕ) g S).lower j ≤ (T₀ : ℤ)) →
      (∀ j, a * (sizes j : ℕ) ≤ B₀) →
      (∀ o ∈ occupied, (M : ℕ) ≤ height o ∧ height o < 2 * (M : ℕ)) → 0 < occupied.card →
      let W := max (BottomCarrierTransfer.workWidth B T₀ (M : ℕ) S g B₀ a) (T₀ + g)
      let base := square W p
      ∃ (K : ParkedTargets E p a (M : ℕ) S) (G : Geometry C E K base g (B + 1) B₀)
        (T : BoundaryTransfer P M (a := a) base.finsetCells),
        T.dense.Agrees (Boundary.macroSubset p a ha sizes occupied height) ∧
        T.sparse.Agrees (parkedBoundary E K ha height occupied.card) ∧
        T.duration = occupied.card * (28 * (M : ℕ)) ∧
        0 < T.duration ∧ T.duration ≤ B * (28 * (M : ℕ)) ∧
        (∀ j, base.lower j = (macroGridBox p a sizes).lower j ∧ base.upper j - base.lower j = (W : ℤ)) := by
  obtain ⟨C, hC, htransfer⟩ := exists_transfer_uniform_threshold hP
  refine ⟨C, hC, ?_⟩
  intro M hM sizes occupied E p a g S B T₀ B₀ ha height hCM hCa hg hgS hIso hB haT haB hQWidth hWidth hh hn
  dsimp only
  let W := max (BottomCarrierTransfer.workWidth B T₀ (M : ℕ) S g B₀ a) (T₀ + g)
  let base := square W p
  let Q := cornerEscapeWorkspace (macroGridBox p a sizes) a (M : ℕ) g S
  have hWSN : T₀ + g ≤ W := Nat.le_max_right _ _
  have hWS : ((T₀ + g : ℕ) : ℤ) ≤ W := by exact_mod_cast hWSN
  have hOut (j : Fin 2) : Q.upper j + (g : ℤ) ≤ base.upper j := by
    have hw := hQWidth j
    change Q.upper j - p j ≤ (T₀ : ℤ) at hw
    change Q.upper j + (g : ℤ) ≤ p j + (W : ℤ)
    push_cast at hWS
    omega
  have hNest : (macroGridBox p a sizes).IsNestedIn Q := carrier_nested_cornerWorkspace p a (M : ℕ) g S sizes
  have hCg : (C : ℤ) ≤ g := by exact_mod_cast (show C ≤ g by omega)
  have hContact : AmbientContact C base (macroGridBox p a sizes) := by
    refine ⟨?_, fun _ => Or.inl rfl, ?_⟩
    · intro j
      have h := hNest j
      have hout := hOut j
      have hg0 := Int.natCast_nonneg g
      refine ⟨le_rfl, h.2.1, ?_⟩
      omega
    · intro j
      right
      have h := (hNest j).2.2
      have hout := hOut j
      omega
  have hbase (j : Fin 2) : (BottomCarrierTransfer.workWidth B T₀ (M : ℕ) S g B₀ a : ℤ) ≤
      base.upper j - base.lower j := by
    change (BottomCarrierTransfer.workWidth B T₀ (M : ℕ) S g B₀ a : ℤ) ≤ p j + (W : ℤ) - p j
    have hN : BottomCarrierTransfer.workWidth B T₀ (M : ℕ) S g B₀ a ≤ W := Nat.le_max_left _ _
    have h : (BottomCarrierTransfer.workWidth B T₀ (M : ℕ) S g B₀ a : ℤ) ≤ W := by exact_mod_cast hN
    omega
  obtain ⟨K, G⟩ := exists_geometry E base g B T₀ B₀ ha M.pos hCM hCa hg hgS hIso hB haT haB
    hQWidth hWidth hContact hOut hbase
  obtain ⟨T, hd, hs, ht⟩ := htransfer M hM E K ha height base g (B + 1) B₀ G hh hn
  refine ⟨K, G, T, hd, hs, ht, ?_, ?_, ?_⟩
  · rw [ht]
    exact Nat.mul_pos hn (Nat.mul_pos (by decide) M.pos)
  · rw [ht]
    exact Nat.mul_le_mul_right _ hB
  · intro j
    constructor
    · rfl
    · change p j + (W : ℤ) - p j = W
      omega

end ContinuousRectangleTilings.ContactCarrierTransfer
