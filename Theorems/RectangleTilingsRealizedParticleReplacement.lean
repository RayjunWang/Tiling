import Theorems.RectangleTilingsDenseContextMovies
import Theorems.RectangleTilingsPreparedNeutralReplacement

/-! # Positive sparse realizations of prepared particle replacements

Nonempty active packets use actual gather/disperse movies. An absent
active side uses the fixed boundary and has no transport stage.
-/

set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section

namespace ContinuousRectangleTilings.RealizedParticleReplacement

open TypedParticle ParticleBoundaryStages ParticleRestGaps DenseDispersalPlan DenseDispersalStages
open scoped Classical

theorem phase_inventory_eq {a : ℕ} (M : ℕ+) {S T : Boundary a} (h : PhaseMatched (M : ℕ) S T) :
    S.inventory M = T.inventory M := by
  simp only [Boundary.inventory, placedInventory_eq_sum]
  apply Finset.sum_congr h.1
  intro p hp
  have he : (PlacedParticle.mk p (S.height p)).kind M = (PlacedParticle.mk p (T.height p)).kind M := by
    funext i
    refine Fin.cases ?_ (fun _ => rfl) i
    exact phase_congr M (Int.natCast_modEq_iff.mpr (h.2 p (h.1.symm ▸ hp)))
  rw [he]

theorem agrees_inventory_eq {a : ℕ} (M : ℕ+) {S T : Boundary a} (h : S.Agrees T) :
    S.inventory M = T.inventory M := phase_inventory_eq M (h.phaseMatched _)

structure BoundaryTransfer (P : Finset (Box 3)) (M : ℕ+) {a : ℕ} (base : Finset (Site 2)) where
  dense : Boundary a
  sparse : Boundary a
  duration : ℕ
  period : (M : ℕ) ∣ duration
  gather : ∀ start : ℤ, ∃ U : Boundary a,
    PositiveBoundaryStage P base sparse U ∅ start duration ∧ PhaseMatched (M : ℕ) U dense
  disperse : ∀ start : ℤ, ∃ U : Boundary a,
    PositiveBoundaryStage P base dense U ∅ start duration ∧ PhaseMatched (M : ℕ) U sparse
  inventory : dense.inventory M = sparse.inventory M

def sideDense {P : Finset (Box 3)} {M : ℕ+} {a : ℕ} {base : Finset (Site 2)}
    (fixed : Boundary a) (T : Option (BoundaryTransfer P M (a := a) base)) : Boundary a :=
  match T with | none => fixed | some T => T.dense

def sideSparse {P : Finset (Box 3)} {M : ℕ+} {a : ℕ} {base : Finset (Site 2)}
    (fixed : Boundary a) (T : Option (BoundaryTransfer P M (a := a) base)) : Boundary a :=
  match T with | none => fixed | some T => T.sparse

def sideDuration {P : Finset (Box 3)} {M : ℕ+} {a : ℕ} {base : Finset (Site 2)}
    (T : Option (BoundaryTransfer P M (a := a) base)) : ℕ :=
  match T with | none => 0 | some T => T.duration

def InputMatched {P : Finset (Box 3)} {M : ℕ+} {a : ℕ} {base : Finset (Site 2)}
    (fixed : Boundary a) (T : Option (BoundaryTransfer P M (a := a) base)) (input : Boundary a) : Prop :=
  match T with | none => input.Agrees fixed | some T => PhaseMatched (M : ℕ) T.dense input

theorem sideDuration_period {P : Finset (Box 3)} {M : ℕ+} {a : ℕ} {base : Finset (Site 2)}
    (T : Option (BoundaryTransfer P M (a := a) base)) : (M : ℕ) ∣ sideDuration T := by
  cases T with
  | none => exact dvd_zero _
  | some T => exact T.period

theorem input_inventory {P : Finset (Box 3)} {M : ℕ+} {a : ℕ} {base : Finset (Site 2)}
    (fixed : Boundary a) (T : Option (BoundaryTransfer P M (a := a) base)) (input : Boundary a)
    (h : InputMatched fixed T input) : (sideSparse fixed T).inventory M = input.inventory M := by
  cases T with
  | none => exact (agrees_inventory_eq M h).symm
  | some T => exact T.inventory.symm.trans (phase_inventory_eq M h)

theorem side_inventory {P : Finset (Box 3)} {M : ℕ+} {a : ℕ} {base : Finset (Site 2)}
    (fixed : Boundary a) (T : Option (BoundaryTransfer P M (a := a) base)) :
    (sideDense fixed T).inventory M = (sideSparse fixed T).inventory M := by
  cases T with
  | none => rfl
  | some T => exact T.inventory

theorem exists_append_matched_uniform_threshold {P : Finset (Box 3)} (hP : TwoAxisCondition P) :
    ∃ C : ℕ, ∀ (M : ℕ), (∀ R ∈ P, ∀ j, (R j : ℕ) ∣ M) →
      ∀ {a H K : ℕ} {base : Finset (Site 2)} {S U V T : Boundary a} {start : ℤ}, C ≤ a → M ∣ H →
      PositiveBoundaryStage P base S U ∅ start H →
      PositiveBoundaryStage P base V T ∅ (start + (H : ℤ)) K → PhaseMatched M U V →
      PositiveBoundaryStage P base S (T.shiftHeight H) ∅ start (H + K) := by
  obtain ⟨C, hjoin⟩ := exists_positive_spanning_join_uniform_threshold hP
  refine ⟨C, ?_⟩
  intro M hM a H K base S U V T start hCa hMH hleft hright hphase
  have hj := hjoin M hM a U V start H 0 hCa (fun p hp => (hleft.outputFits p hp).1) hMH (dvd_zero M) hphase
  rw [spanningJoin_eq_joinRegion U V start H 0 (fun p hp => (hleft.outputFits p hp).1), Nat.add_zero] at hj
  simpa only [Finset.union_empty] using hleft.append hright hj

theorem exists_dense_context_transfer_uniform_threshold {P : Finset (Box 3)} (hP : TwoAxisCondition P)
    {sizes : Box 2} {occupied : Finset (Offset sizes)} {axis : Fin 2} :
    ∃ C : ℕ, 0 < C ∧ ∀ (M : ℕ+), (∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)) →
      ∀ {p : Site 2} {a S : ℕ} (E : PeelingOrder occupied axis)
        (K : ParkedTargets E p a (M : ℕ) S) (ha : 0 < a) (fixed : Boundary a)
        (height : Offset sizes → ℕ) (base : HalfOpenLatticeBox 2) (g N B₀ : ℕ)
        (G : DenseContextMovies.Geometry C E K fixed base g N B₀) (H : ℕ),
      (M : ℕ) ∣ H → 4 * (M : ℕ) ≤ H →
      (∀ o ∈ occupied, (M : ℕ) ≤ height o ∧ height o < 2 * (M : ℕ)) →
      (∀ u ∈ fixed.anchors, fixed.height u ≤ H) → 0 < occupied.card →
      ∃ T : BoundaryTransfer P M (a := a) base.finsetCells,
        T.dense = DenseContextMovies.denseBoundary G ha height ∧
        T.sparse = DenseContextMovies.sparseBoundary G ha height ∧ T.duration = occupied.card * (6 * H) := by
  obtain ⟨C, hC, hmovie⟩ := DenseContextMovies.exists_dense_context_movies_uniform_threshold
    (occupied := occupied) (axis := axis) hP
  refine ⟨C, hC, ?_⟩
  intro M hM p a S E K ha fixed height base g N B₀ G H hMH h4H hh hfixed hn
  have hd := DenseContextMovies.wholePose_start_agrees G ha height
  have hs := DenseContextMovies.wholePose_finish_agrees G ha height
  have hinv : (DenseContextMovies.denseBoundary G ha height).inventory M =
      (DenseContextMovies.sparseBoundary G ha height).inventory M :=
    (agrees_inventory_eq M hd).symm.trans
      ((DenseContextMovies.wholePose_inventory_preserved M G ha height 0 occupied.card).trans
        (agrees_inventory_eq M hs))
  let T : BoundaryTransfer P M (a := a) base.finsetCells :=
    { dense := DenseContextMovies.denseBoundary G ha height
      sparse := DenseContextMovies.sparseBoundary G ha height
      duration := occupied.card * (6 * H)
      period := dvd_mul_of_dvd_right (dvd_mul_of_dvd_right hMH 6) occupied.card
      gather := by
        intro start
        obtain ⟨U, V, _, _, hV, hpV⟩ := hmovie M hM E K ha fixed height base g N B₀ G H hMH h4H hh hfixed hn start
        exact ⟨V, hV, hpV⟩
      disperse := by
        intro start
        obtain ⟨U, V, hU, hpU, _, _⟩ := hmovie M hM E K ha fixed height base g N B₀ G H hMH h4H hh hfixed hn start
        exact ⟨U, hU, hpU⟩
      inventory := hinv }
  exact ⟨T, rfl, rfl, rfl⟩

/-- Gather a nonempty input, use the actual prepared primitive, and
disperse a nonempty output. Missing active sides contribute no transport
stage. All internal reserves are filled by positive joins. -/
theorem exists_realized_replacement_uniform_threshold {P : Finset (Box 3)} (hP : TwoAxisCondition P) :
    ∃ C : ℕ, ∀ (M : ℕ+), (∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)) →
      ∀ {a H : ℕ} {base : Finset (Site 2)} (fixed : Boundary a)
        (left right : Option (BoundaryTransfer P M (a := a) base)) (x y : Inventory M) (start : ℤ)
        (R : ReplacementStage P M base fixed x y (start + (sideDuration left : ℤ)) H),
      C ≤ a → (M : ℕ) ∣ H → InputMatched fixed left R.input →
      PhaseMatched (M : ℕ) R.output (sideDense fixed right) →
      (Replacement P M x y ∨ Replacement P M y x) →
      ∃ T : ReplacementStage P M base fixed x y start (sideDuration left + H + sideDuration right),
        T.input = sideSparse fixed left ∧ PhaseMatched (M : ℕ) T.output (sideSparse fixed right) ∧
        ContextReplacement (Replacement P M) (T.input.inventory M) (T.output.inventory M) ∧
        (M : ℕ) ∣ sideDuration left + H + sideDuration right := by
  obtain ⟨C, happend⟩ := exists_append_matched_uniform_threshold hP
  refine ⟨C, ?_⟩
  intro M hM a H base fixed left right x y start R hCa hMH hleft hright hrule
  have hfirst : ∃ U : Boundary a,
      PositiveBoundaryStage P base (sideSparse fixed left) U ∅ start (sideDuration left + H) ∧
      PhaseMatched (M : ℕ) U R.output := by
    cases left with
    | none =>
      refine ⟨R.output, ?_, ⟨rfl, fun _ _ => Nat.ModEq.refl _⟩⟩
      simpa only [sideDuration, sideSparse, Nat.zero_add, Nat.cast_zero, add_zero] using
        (ParticleTransportStages.PositiveBoundaryStage.of_agrees R.positive hleft ⟨rfl, fun _ _ => rfl⟩)
    | some L =>
      obtain ⟨U, hU, hpU⟩ := L.gather start
      have hpositive := happend (M : ℕ) hM hCa L.period hU R.positive (hpU.trans hleft)
      exact ⟨_, hpositive, (show PhaseMatched (M : ℕ) R.output R.output from
        ⟨rfl, fun _ _ => Nat.ModEq.refl _⟩).shiftHeight_left L.period⟩
  obtain ⟨U, hU, hpU⟩ := hfirst
  have hperiod : (M : ℕ) ∣ sideDuration left + H := dvd_add (sideDuration_period left) hMH
  have hfinal : ∃ V : Boundary a,
      PositiveBoundaryStage P base (sideSparse fixed left) V ∅ start (sideDuration left + H + sideDuration right) ∧
      PhaseMatched (M : ℕ) V (sideSparse fixed right) := by
    cases right with
    | none =>
      exact ⟨U, by simpa only [sideDuration, Nat.add_zero] using hU, hpU.trans hright⟩
    | some T =>
      obtain ⟨V, hV, hpV⟩ := T.disperse (start + ((sideDuration left + H : ℕ) : ℤ))
      have hpositive := happend (M : ℕ) hM hCa hperiod hU hV (hpU.trans hright)
      exact ⟨_, hpositive, hpV.shiftHeight_left hperiod⟩
  obtain ⟨V, hV, hpV⟩ := hfinal
  have hin : (sideSparse fixed left).inventory M = fixed.inventory M + x :=
    (input_inventory fixed left R.input hleft).trans R.inputInventory
  have houtCanonical : R.output.inventory M = (sideSparse fixed right).inventory M :=
    (phase_inventory_eq M hright).trans (side_inventory fixed right)
  have hout : V.inventory M = fixed.inventory M + y :=
    (phase_inventory_eq M hpV).trans (houtCanonical.symm.trans R.outputInventory)
  let T : ReplacementStage P M base fixed x y start (sideDuration left + H + sideDuration right) :=
    ⟨sideSparse fixed left, V, hV, hin, hout⟩
  exact ⟨T, rfl, hpV, T.contextReplacement hrule, dvd_add hperiod (sideDuration_period right)⟩

def Realizes {a : ℕ} (P : Finset (Box 3)) (M : ℕ+) (base : Finset (Site 2))
    (fixed : Boundary a) (x y : Inventory M) (input output : Boundary a) (start : ℤ) (H : ℕ) : Prop :=
  ∃ T : ReplacementStage P M base fixed x y start H,
    T.input = input ∧ PhaseMatched (M : ℕ) T.output output ∧
      ContextReplacement (Replacement P M) (T.input.inventory M) (T.output.inventory M)

theorem phase_symm {a M : ℕ} {S T : Boundary a} (h : PhaseMatched M S T) : PhaseMatched M T S :=
  ⟨h.1.symm, fun p hp => (h.2 p (h.1.symm ▸ hp)).symm⟩

theorem phase_append_right {a M : ℕ} (F : Boundary a) {A B : Boundary a} (h : PhaseMatched M A B)
    (hA : Disjoint F.footprints A.footprints) (hB : Disjoint F.footprints B.footprints) :
    PhaseMatched M (F.append A hA) (F.append B hB) := by
  refine ⟨by change F.anchors ∪ A.anchors = F.anchors ∪ B.anchors; rw [h.1], ?_⟩
  intro p hp
  change Nat.ModEq M (if p ∈ F.anchors then F.height p else A.height p)
    (if p ∈ F.anchors then F.height p else B.height p)
  by_cases hf : p ∈ F.anchors
  · simp only [if_pos hf]
    exact Nat.ModEq.refl _
  · rw [if_neg hf, if_neg hf]
    exact h.2 p ((Finset.mem_union.mp hp).resolve_left hf)

theorem macro_height_modEq_of_inventory {a b c : ℕ} (M : ℕ+) (p : Site 2) (ha : 0 < a) (sizes : Box 2)
    (hinv : (Boundary.macro p a ha sizes b).inventory M = (Boundary.macro p a ha sizes c).inventory M) :
    Nat.ModEq (M : ℕ) b c := by
  rw [Boundary.macro_inventory, Boundary.macro_inventory] at hinv
  let o : Offset sizes := fun j => ⟨0, (sizes j).pos⟩
  have hmem : (PlacedParticle.mk (macroCellAnchor p a o) b).kind M ∈
      placedInventory M (Finset.univ : Finset (Offset sizes)) (fun u => ⟨macroCellAnchor p a u, b⟩) :=
    Multiset.mem_map.mpr ⟨o, Finset.mem_val.mpr (Finset.mem_univ _), rfl⟩
  rw [hinv] at hmem
  obtain ⟨u, _, he⟩ := Multiset.mem_map.mp hmem
  have hp := congrFun he 0
  change phase M (c : ℤ) = phase M (b : ℤ) at hp
  have hz : Int.ModEq ((M : ℕ) : ℤ) (c : ℤ) (b : ℤ) := by
    change (c : ℤ) % (M : ℕ) = (b : ℤ) % (M : ℕ)
    simpa only [phase_coe] using congrArg (fun k : Fin (M : ℕ) => (k.val : ℤ)) hp
  exact (Int.natCast_modEq_iff.mp hz).symm

theorem macro_phase_of_inventory {a b c : ℕ} (M : ℕ+) (p : Site 2) (ha : 0 < a) (sizes : Box 2)
    (hinv : (Boundary.macro p a ha sizes b).inventory M = (Boundary.macro p a ha sizes c).inventory M) :
    PhaseMatched (M : ℕ) (Boundary.macro p a ha sizes b) (Boundary.macro p a ha sizes c) :=
  ⟨rfl, fun _ _ => macro_height_modEq_of_inventory M p ha sizes hinv⟩

theorem canonical_macro_tile_inventory (M : ℕ+) (R : Box 3) (p : Site 2) (a : ℕ) (ha : 0 < a)
    (hphase : Nat.ModEq (M : ℕ) a 1) (z : ℤ) :
    (Boundary.macro p a ha (tailBox R) (canonicalHeight M z)).inventory M = tilePacket M R p z := by
  rw [Boundary.macro_inventory]
  exact physicalTilePacketInventory_of_modEq M R p a _ hphase z (canonicalHeight_modEq M z)

theorem offset_univ_card_pos (sizes : Box 2) : 0 < (Finset.univ : Finset (Offset sizes)).card :=
  Finset.card_pos.mpr ⟨fun j => ⟨0, (sizes j).pos⟩, Finset.mem_univ _⟩

theorem macroSubset_univ_agrees_macro (p : Site 2) (a : ℕ) (ha : 0 < a) (sizes : Box 2) (h : ℕ) :
    (Boundary.macroSubset p a ha sizes Finset.univ (fun _ => h)).Agrees (Boundary.macro p a ha sizes h) := by
  refine ⟨rfl, ?_⟩
  intro u hu
  obtain ⟨o, _, rfl⟩ := Finset.mem_map.mp hu
  exact Boundary.ofIndexed_height _ _ _ _ _ _

theorem macro_unit_agrees_single (p : Site 2) (a : ℕ) (ha : 0 < a) (h : ℕ) :
    (Boundary.macro p a ha (fun _ => 1) h).Agrees (Boundary.single a p h) := by
  have hanchor (o : Offset (fun _ : Fin 2 => (1 : ℕ+))) : macroCellAnchor p a o = p := by
    funext j
    simp [macroCellAnchor]
  refine ⟨?_, fun _ _ => rfl⟩
  change (Finset.univ.map (macroAnchorEmbedding p a ha (fun _ => 1))) = {p}
  ext u
  simp only [Finset.mem_map, Finset.mem_univ, true_and, Finset.mem_singleton]
  constructor
  · rintro ⟨o, rfl⟩
    exact hanchor o
  · rintro rfl
    exact ⟨fun _ => ⟨0, Nat.zero_lt_one⟩, hanchor _⟩

theorem full_dense_phase_macro {C a M S g N B₀ : ℕ} {sizes : Box 2} {axis : Fin 2} {p : Site 2}
    {E : PeelingOrder (Finset.univ : Finset (Offset sizes)) axis}
    {K : ParkedTargets E p a M S} {fixed : Boundary a} {base : HalfOpenLatticeBox 2}
    (G : DenseContextMovies.Geometry C E K fixed base g N B₀) (ha : 0 < a) (h : ℕ)
    (hc : Disjoint fixed.footprints (Boundary.macro p a ha sizes h).footprints) :
    PhaseMatched M (DenseContextMovies.denseBoundary G ha (fun _ => h))
      (fixed.append (Boundary.macro p a ha sizes h) hc) :=
  (DenseContextMovies.agrees_append_right fixed (macroSubset_univ_agrees_macro p a ha sizes h)
    (G.fixed_disjoint_macroSubset ha Finset.univ (fun _ => h)) hc).phaseMatched M

theorem exists_realized_macro_uniform_threshold {P : Finset (Box 3)} (hP : TwoAxisCondition P) :
    ∃ C : ℕ, ∀ (M : ℕ+), (∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)) →
      ∀ {a H : ℕ} {base : Finset (Site 2)} (ha : 0 < a) (fixed : Boundary a)
        (L T : BoundaryTransfer P M (a := a) base) (p : Site 2) (sizes : Box 2) (b c bl cr : ℕ)
        (hi : Disjoint fixed.footprints (Boundary.macro p a ha sizes b).footprints)
        (ho : Disjoint fixed.footprints (Boundary.macro p a ha sizes c).footprints)
        (hl : Disjoint fixed.footprints (Boundary.macro p a ha sizes bl).footprints)
        (hr : Disjoint fixed.footprints (Boundary.macro p a ha sizes cr).footprints)
        (x y : Inventory M) (start : ℤ), C ≤ a → (M : ℕ) ∣ H →
      PositiveBoundaryStage P base (fixed.append (Boundary.macro p a ha sizes b) hi)
        (fixed.append (Boundary.macro p a ha sizes c) ho) ∅ (start + (L.duration : ℤ)) H →
      (fixed.append (Boundary.macro p a ha sizes b) hi).inventory M = fixed.inventory M + x →
      (fixed.append (Boundary.macro p a ha sizes c) ho).inventory M = fixed.inventory M + y →
      (Boundary.macro p a ha sizes bl).inventory M = x →
      (Boundary.macro p a ha sizes cr).inventory M = y →
      PhaseMatched (M : ℕ) L.dense (fixed.append (Boundary.macro p a ha sizes bl) hl) →
      PhaseMatched (M : ℕ) T.dense (fixed.append (Boundary.macro p a ha sizes cr) hr) →
      (Replacement P M x y ∨ Replacement P M y x) →
      Realizes P M base fixed x y L.sparse T.sparse start (L.duration + H + T.duration) := by
  obtain ⟨C, hreal⟩ := exists_realized_replacement_uniform_threshold hP
  refine ⟨C, ?_⟩
  intro M hM a H base ha fixed L T p sizes b c bl cr hi ho hl hr x y start hCa hMH hstage hin hout hbl hcr hL hT hrule
  have hb : (Boundary.macro p a ha sizes b).inventory M = x :=
    add_left_cancel ((Boundary.append_inventory fixed _ ha M hi).symm.trans hin)
  have hc : (Boundary.macro p a ha sizes c).inventory M = y :=
    add_left_cancel ((Boundary.append_inventory fixed _ ha M ho).symm.trans hout)
  have hpL := hL.trans (phase_append_right fixed (macro_phase_of_inventory M p ha sizes (hbl.trans hb.symm)) hl hi)
  have hpR := (phase_symm (phase_append_right fixed (macro_phase_of_inventory M p ha sizes (hcr.trans hc.symm)) hr ho)).trans
    (phase_symm hT)
  let R : ReplacementStage P M base fixed x y (start + (sideDuration (some L) : ℤ)) H :=
    ⟨_, _, hstage, hin, hout⟩
  obtain ⟨V, hVi, hVp, hVc, _⟩ := hreal M hM fixed (some L) (some T) x y start R hCa hMH hpL hpR hrule
  exact ⟨V, hVi, hVp, hVc⟩

theorem exists_realized_neutral_uniform_threshold {P : Finset (Box 3)} (hP : TwoAxisCondition P) :
    ∃ C : ℕ, ∀ (M : ℕ+), (∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)) →
      ∀ {a H : ℕ} {base : Finset (Site 2)} (_ha : 0 < a) (fixed A : Boundary a)
        (hc : Disjoint fixed.footprints A.footprints) (T : BoundaryTransfer P M (a := a) base) (r : Inventory M),
      C ≤ a → (M : ℕ) ∣ H → A.inventory M = r → Replacement P M 0 r →
      PhaseMatched (M : ℕ) T.dense (fixed.append A hc) →
      (∀ s : ℤ, PositiveBoundaryStage P base fixed (fixed.append A hc) ∅ s H ∧
        PositiveBoundaryStage P base (fixed.append A hc) fixed ∅ s H) →
      ∀ start : ℤ,
      Realizes P M base fixed 0 r fixed T.sparse start (H + T.duration) ∧
      Realizes P M base fixed r 0 T.sparse fixed start (T.duration + H) := by
  obtain ⟨C, hreal⟩ := exists_realized_replacement_uniform_threshold hP
  refine ⟨C, ?_⟩
  intro M hM a H base ha fixed A hc T r hCa hMH hAi hrule hmatch hstages start
  have hfull : (fixed.append A hc).inventory M = fixed.inventory M + r := by
    rw [Boundary.append_inventory fixed A ha M hc, hAi]
  let Rb : ReplacementStage P M base fixed 0 r (start + (sideDuration (none : Option (BoundaryTransfer P M (a := a) base)) : ℤ)) H :=
    ⟨fixed, fixed.append A hc, by simpa only [sideDuration, Nat.cast_zero, add_zero] using (hstages start).1,
      (add_zero _).symm, hfull⟩
  let Rd : ReplacementStage P M base fixed r 0 (start + (sideDuration (some T) : ℤ)) H :=
    ⟨fixed.append A hc, fixed, (hstages (start + (T.duration : ℤ))).2, hfull, (add_zero _).symm⟩
  obtain ⟨B, hBi, hBp, hBc, _⟩ := hreal M hM fixed none (some T) 0 r start Rb hCa hMH
    ⟨rfl, fun _ _ => rfl⟩ (phase_symm hmatch) (Or.inl hrule)
  obtain ⟨D, hDi, hDp, hDc, _⟩ := hreal M hM fixed (some T) none r 0 start Rd hCa hMH hmatch
    ⟨rfl, fun _ _ => Nat.ModEq.refl _⟩ (Or.inr hrule)
  have hb : Realizes P M base fixed 0 r fixed T.sparse start
      (sideDuration (none : Option (BoundaryTransfer P M (a := a) base)) + H + sideDuration (some T)) :=
    ⟨B, hBi, hBp, hBc⟩
  have hd : Realizes P M base fixed r 0 T.sparse fixed start
      (sideDuration (some T) + H + sideDuration (none : Option (BoundaryTransfer P M (a := a) base))) :=
    ⟨D, hDi, hDp, hDc⟩
  exact ⟨by simpa only [sideDuration, Nat.zero_add] using hb, by simpa only [sideDuration, Nat.add_zero] using hd⟩

theorem exists_realized_line_threshold {P : Finset (Box 3)} (hP : TwoAxisCondition P)
    (M : ℕ+) (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)) :
    ∃ C : ℕ, 0 < C ∧ ∀ (base : HalfOpenLatticeBox 2) (a : ℕ) (ha : 0 < a)
      (fixed : Boundary a) (axis : Fin 2) (p : Site 2) (z : ℤ)
      (T : BoundaryTransfer P M (a := a) base.finsetCells),
      let A := Boundary.macro p a ha (axisBar axis M) (canonicalHeight M z)
      ∀ hc : Disjoint fixed.footprints A.footprints,
      SparseDetourStages.StageGeometry C base fixed.anchors (SparseDetours.square a)
        (macroGridBox p a (axisBar axis M)) → C ≤ a → C ≤ (M : ℕ) → Nat.ModEq (M : ℕ) a 1 →
      fixed.Fits base.finsetCells (4 * (M : ℕ)) → PhaseMatched (M : ℕ) T.dense (fixed.append A hc) →
      ∀ start : ℤ,
      Realizes P M base.finsetCells fixed 0 (phaseRow M axis (anchorAtHeight p z)) fixed T.sparse start
        (4 * (M : ℕ) + T.duration) ∧
      Realizes P M base.finsetCells fixed (phaseRow M axis (anchorAtHeight p z)) 0 T.sparse fixed start
        (T.duration + 4 * (M : ℕ)) := by
  obtain ⟨Cn, hneutral⟩ := exists_realized_neutral_uniform_threshold hP
  obtain ⟨Cl, hCl, hline⟩ := exists_prepared_lineBoundaryStage_threshold hP M hM
  refine ⟨max Cn Cl, hCl.trans_le (Nat.le_max_right _ _), ?_⟩
  intro base a ha fixed axis p z T
  dsimp only
  intro hc hG hCa hCM hphase hfixed hmatch start
  have hCna : Cn ≤ a := (Nat.le_max_left _ _).trans hCa
  have hCla : Cl ≤ a := (Nat.le_max_right _ _).trans hCa
  have hClM : Cl ≤ (M : ℕ) := (Nat.le_max_right _ _).trans hCM
  have hfamily (s : ℤ) :
      PositiveBoundaryStage P base.finsetCells fixed
        (fixed.append (Boundary.macro p a ha (axisBar axis M) (canonicalHeight M z)) hc) ∅ s (4 * (M : ℕ)) ∧
      PositiveBoundaryStage P base.finsetCells
        (fixed.append (Boundary.macro p a ha (axisBar axis M) (canonicalHeight M z)) hc) fixed ∅ s (4 * (M : ℕ)) := by
    obtain ⟨hc', hb, hd, _⟩ := hline base a ha fixed axis p s z
      (hG.mono (Nat.le_max_right _ _)) hCla hClM hphase hfixed
    exact ⟨hb, hd⟩
  have hAi : (Boundary.macro p a ha (axisBar axis M) (canonicalHeight M z)).inventory M =
      phaseRow M axis (anchorAtHeight p z) := by
    rw [Boundary.macro_inventory]
    exact physicalRow_inventory M axis p a _ z hphase (canonicalHeight_modEq M z)
  exact hneutral M hM ha fixed _ hc T _ hCna (dvd_mul_left _ _) hAi
    (Replacement.line axis (anchorAtHeight p z)) hmatch hfamily start

theorem exists_realized_phaseZero_threshold {P : Finset (Box 3)} (hP : TwoAxisCondition P)
    (M : ℕ+) (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)) :
    ∃ C : ℕ, 0 < C ∧ ∀ (base : HalfOpenLatticeBox 2) (a : ℕ)
      (fixed : Boundary a) (p : Site 2) (T : BoundaryTransfer P M (a := a) base.finsetCells),
      let A := Boundary.single a p (M : ℕ)
      ∀ hc : Disjoint fixed.footprints A.footprints,
      SparseDetourStages.StageGeometry C base fixed.anchors (SparseDetours.square a) (SparseDetours.square a p) →
      C ≤ a → C ≤ (M : ℕ) → fixed.Fits base.finsetCells (4 * (M : ℕ)) →
      PhaseMatched (M : ℕ) T.dense (fixed.append A hc) → ∀ start : ℤ,
      Realizes P M base.finsetCells fixed 0 (inventoryAtom M (anchorAtHeight p 0)) fixed T.sparse start
        (4 * (M : ℕ) + T.duration) ∧
      Realizes P M base.finsetCells fixed (inventoryAtom M (anchorAtHeight p 0)) 0 T.sparse fixed start
        (T.duration + 4 * (M : ℕ)) := by
  obtain ⟨Cn, hneutral⟩ := exists_realized_neutral_uniform_threshold hP
  obtain ⟨Cz, hCz, hzero⟩ := exists_prepared_phaseZeroBoundaryStage_threshold hP M hM
  refine ⟨max Cn Cz, hCz.trans_le (Nat.le_max_right _ _), ?_⟩
  intro base a fixed p T
  dsimp only
  intro hc hG hCa hCM hfixed hmatch start
  have hCna : Cn ≤ a := (Nat.le_max_left _ _).trans hCa
  have hCza : Cz ≤ a := (Nat.le_max_right _ _).trans hCa
  have ha : 0 < a := hCz.trans_le hCza
  have hCzM : Cz ≤ (M : ℕ) := (Nat.le_max_right _ _).trans hCM
  have hfamily (s : ℤ) :
      PositiveBoundaryStage P base.finsetCells fixed (fixed.append (Boundary.single a p (M : ℕ)) hc) ∅ s (4 * (M : ℕ)) ∧
      PositiveBoundaryStage P base.finsetCells (fixed.append (Boundary.single a p (M : ℕ)) hc) fixed ∅ s (4 * (M : ℕ)) := by
    obtain ⟨hc', hb, hd, _⟩ := hzero base a fixed p s (hG.mono (Nat.le_max_right _ _)) hCza hCzM hfixed
    exact ⟨hb, hd⟩
  have hAi : (Boundary.single a p (M : ℕ)).inventory M = inventoryAtom M (anchorAtHeight p 0) := by
    rw [Boundary.single_inventory]
    unfold inventoryAtom
    exact congrArg (fun t : TypeAtPeriod M => ({t} : Inventory M)) (phaseZero_kind M p)
  exact hneutral M hM ha fixed _ hc T _ hCna (dvd_mul_left _ _) hAi (Replacement.phaseZero p) hmatch hfamily start

/-- Both orientations of the original tile replacement are realized
between actual parked layouts, with gather and disperse on both sides. -/
theorem exists_realized_tile_threshold {P : Finset (Box 3)} (hP : TwoAxisCondition P)
    (M : ℕ+) (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)) :
    ∃ C : ℕ, 0 < C ∧ ∀ (base : HalfOpenLatticeBox 2) (a : ℕ) (ha : 0 < a)
      (fixed : Boundary a) (R : ↥P) (p : Site 2) (z : ℤ)
      (L T : BoundaryTransfer P M (a := a) base.finsetCells)
      (hl : Disjoint fixed.footprints
        (Boundary.macro p a ha (tailBox R.val) (canonicalHeight M z)).footprints)
      (hr : Disjoint fixed.footprints
        (Boundary.macro p a ha (tailBox R.val) (canonicalHeight M (z + (R.val 0 : ℤ)))).footprints),
      SparseDetourStages.StageGeometry C base fixed.anchors (SparseDetours.square a) (updatePacketFootprint R.val a p) →
      C ≤ a → Nat.ModEq (M : ℕ) a 1 → fixed.Fits base.finsetCells (4 * (M : ℕ)) →
      PhaseMatched (M : ℕ) L.dense (fixed.append
        (Boundary.macro p a ha (tailBox R.val) (canonicalHeight M z)) hl) →
      PhaseMatched (M : ℕ) T.dense (fixed.append
        (Boundary.macro p a ha (tailBox R.val) (canonicalHeight M (z + (R.val 0 : ℤ)))) hr) →
      ∀ start : ℤ,
      Realizes P M base.finsetCells fixed (tilePacket M R.val p z) (tilePacket M R.val p (z + (R.val 0 : ℤ)))
        L.sparse T.sparse start (L.duration + 4 * (M : ℕ) + T.duration) ∧
      Realizes P M base.finsetCells fixed (tilePacket M R.val p (z + (R.val 0 : ℤ))) (tilePacket M R.val p z)
        T.sparse L.sparse start (T.duration + 4 * (M : ℕ) + L.duration) := by
  obtain ⟨Cg, hgeneric⟩ := exists_realized_macro_uniform_threshold hP
  obtain ⟨Ct, hCt, htile⟩ := exists_prepared_tileBoundaryStage_threshold hP M hM
  refine ⟨max Cg Ct, hCt.trans_le (Nat.le_max_right _ _), ?_⟩
  intro base a ha fixed R p z L T hl hr hG hCa hphase hfixed hL hT start
  have hCga : Cg ≤ a := (Nat.le_max_left _ _).trans hCa
  have hCta : Ct ≤ a := (Nat.le_max_right _ _).trans hCa
  have hG' := hG.mono (Nat.le_max_right Cg Ct)
  obtain ⟨hf, _⟩ := htile base a ha fixed R p (start + (L.duration : ℤ)) z hG' hCta hphase hfixed
  obtain ⟨_, hr'⟩ := htile base a ha fixed R p (start + (T.duration : ℤ)) z hG' hCta hphase hfixed
  obtain ⟨bf, cf, _, _, _, hif, hof, hffit, hgfit, hdf, htf, hfin, hfout⟩ := hf
  obtain ⟨br, cr, _, _, _, hir, hor, hrfit, hsfit, hdr, htr, hrin, hrout⟩ := hr'
  have hforward : PositiveBoundaryStage P base.finsetCells
      (fixed.append (Boundary.macro p a ha (tailBox R.val) bf) hif)
      (fixed.append (Boundary.macro p a ha (tailBox R.val) cf) hof) ∅
      (start + (L.duration : ℤ)) (4 * (M : ℕ)) :=
    ⟨hffit, hgfit, Finset.empty_subset _, hdf, by simp, htf⟩
  have hreverse : PositiveBoundaryStage P base.finsetCells
      (fixed.append (Boundary.macro p a ha (tailBox R.val) br) hir)
      (fixed.append (Boundary.macro p a ha (tailBox R.val) cr) hor) ∅
      (start + (T.duration : ℤ)) (4 * (M : ℕ)) :=
    ⟨hrfit, hsfit, Finset.empty_subset _, hdr, by simp, htr⟩
  exact ⟨hgeneric M hM ha fixed L T p (tailBox R.val) bf cf (canonicalHeight M z)
      (canonicalHeight M (z + (R.val 0 : ℤ))) hif hof hl hr _ _ start hCga (dvd_mul_left _ _)
      hforward hfin hfout (canonical_macro_tile_inventory M R.val p a ha hphase z)
      (canonical_macro_tile_inventory M R.val p a ha hphase (z + (R.val 0 : ℤ))) hL hT
      (Or.inl (Replacement.tile R p z)),
    hgeneric M hM ha fixed T L p (tailBox R.val) br cr (canonicalHeight M (z + (R.val 0 : ℤ)))
      (canonicalHeight M z) hir hor hr hl _ _ start hCga (dvd_mul_left _ _)
      hreverse hrin hrout (canonical_macro_tile_inventory M R.val p a ha hphase (z + (R.val 0 : ℤ)))
      (canonical_macro_tile_inventory M R.val p a ha hphase z) hT hL
      (Or.inr (Replacement.tile R p z))⟩

end ContinuousRectangleTilings.RealizedParticleReplacement
