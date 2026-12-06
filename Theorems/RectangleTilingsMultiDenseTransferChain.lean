import Theorems.RectangleTilingsMultiDenseContextMovies
import Theorems.RectangleTilingsProtectedRelationLayout

/-! Sequential positive transfer of finitely many genuine dense carriers. -/

set_option autoImplicit false
set_option maxHeartbeats 3000000
noncomputable section

namespace ContinuousRectangleTilings.MultiDenseTransferChain
open TypedParticle ParticleBoundaryStages ParticleRestGaps SparseDetours SparseDetourStages
open RealizedParticleReplacement MultiDenseContextMovies
open scoped Classical

structure IsFamilyBoundary {ι : Type*} {a : ℕ} (I : Finset ι)
    (packet : ι → Boundary a) (S : Boundary a) : Prop where
  anchors : S.anchors = I.biUnion (fun i => (packet i).anchors)
  height : ∀ i ∈ I, ∀ u ∈ (packet i).anchors, S.height u = (packet i).height u

theorem IsFamilyBoundary.footprints {ι : Type*} {a : ℕ} {I : Finset ι}
    {packet : ι → Boundary a} {S : Boundary a} (h : IsFamilyBoundary I packet S) :
    S.footprints = I.biUnion (fun i => (packet i).footprints) := by
  ext u
  simp only [Boundary.footprints, h.anchors, Finset.mem_biUnion]
  constructor
  · rintro ⟨v, ⟨i, hi, hv⟩, hu⟩
    exact ⟨i, hi, v, hv, hu⟩
  · rintro ⟨i, hi, v, hv, hu⟩
    exact ⟨v, ⟨i, hi, hv⟩, hu⟩

theorem IsFamilyBoundary.agrees {ι : Type*} {a : ℕ} {I : Finset ι}
    {packet : ι → Boundary a} {S T : Boundary a}
    (hS : IsFamilyBoundary I packet S) (hT : IsFamilyBoundary I packet T) : S.Agrees T := by
  refine ⟨hS.anchors.trans hT.anchors.symm, ?_⟩
  intro u hu
  rw [hS.anchors] at hu
  obtain ⟨i, hi, hu⟩ := Finset.mem_biUnion.mp hu
  exact (hS.height i hi u hu).trans (hT.height i hi u hu).symm

theorem exists_familyBoundary {ι : Type*} {a : ℕ} (ha : 0 < a) (I : Finset ι)
    (packet : ι → Boundary a)
    (hd : (I : Set ι).PairwiseDisjoint (fun i => (packet i).footprints)) :
    ∃ S : Boundary a, IsFamilyBoundary I packet S := by
  obtain ⟨S, haS, _, hhS, _, _, _⟩ := exists_boundary_family a ha I packet hd
  exact ⟨S, haS, hhS⟩

theorem append_family_agrees {ι : Type*} [DecidableEq ι] {a : ℕ} {I : Finset ι} {i : ι}
    {packet packet' : ι → Boundary a} {waiting full : Boundary a}
    (hi : i ∈ I) (hw : IsFamilyBoundary (I.erase i) packet waiting)
    (hf : IsFamilyBoundary I packet' full)
    (he : ∀ j ∈ I.erase i, packet j = packet' j)
    (hc : Disjoint waiting.footprints (packet' i).footprints) :
    (waiting.append (packet' i) hc).Agrees full := by
  have hanchors : waiting.anchors ∪ (packet' i).anchors = full.anchors := by
    rw [hw.anchors, hf.anchors]
    ext u
    simp only [Finset.mem_union, Finset.mem_biUnion]
    constructor
    · rintro (⟨j, hj, hu⟩ | hu)
      · exact ⟨j, (Finset.mem_erase.mp hj).2, (he j hj) ▸ hu⟩
      · exact ⟨i, hi, hu⟩
    · rintro ⟨j, hj, hu⟩
      by_cases hji : j = i
      · exact Or.inr (hji ▸ hu)
      · have hj' : j ∈ I.erase i := Finset.mem_erase.mpr ⟨hji, hj⟩
        exact Or.inl ⟨j, hj', (he j hj').symm ▸ hu⟩
  refine ⟨hanchors, ?_⟩
  intro u hu
  by_cases huw : u ∈ waiting.anchors
  · have hmem := huw
    rw [hw.anchors] at hmem
    obtain ⟨j, hj, huj⟩ := Finset.mem_biUnion.mp hmem
    change (if u ∈ waiting.anchors then waiting.height u else (packet' i).height u) = full.height u
    rw [if_pos huw, hw.height j hj u huj]
    exact (congrArg (fun B : Boundary a => B.height u) (he j hj)).trans
      (hf.height j (Finset.mem_erase.mp hj).2 u ((he j hj) ▸ huj)).symm
  · have hui : u ∈ (packet' i).anchors := (Finset.mem_union.mp hu).resolve_left huw
    change (if u ∈ waiting.anchors then waiting.height u else (packet' i).height u) = full.height u
    rw [if_neg huw]
    exact (hf.height i hi u hui).symm

def stagePacket {P : Finset (Box 3)} {M : ℕ+} {a N : ℕ}
    {work : Fin N → HalfOpenLatticeBox 2}
    (T : ∀ j, BoundaryTransfer P M (a := a) (work j).finsetCells) (t : ℕ) (j : Fin N) : Boundary a :=
  if j.val < t then (T j).sparse else (T j).dense

/-- Reverse a checked transfer, using its actual gather stage as the
forward stage and preserving its literal duration. -/
def reverseTransfer {P : Finset (Box 3)} {M : ℕ+} {a : ℕ} {base : Finset (Site 2)}
    (T : BoundaryTransfer P M (a := a) base) : BoundaryTransfer P M (a := a) base where
  dense := T.sparse
  sparse := T.dense
  duration := T.duration
  period := T.period
  gather := T.disperse
  disperse := T.gather
  inventory := T.inventory.symm

/-- Transfer all selected carriers in sequence. The hypotheses name
only local work rectangles and whole waiting-carrier geometry; every
ambient stage and every internal join is constructed in the proof. -/
theorem exists_multi_disperse_chain_uniform_threshold {P : Finset (Box 3)} (hP : TwoAxisCondition P) :
    ∃ C : ℕ, 0 < C ∧ ∀ (M : ℕ+), (∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)) →
      ∀ {N : ℕ} (a : ℕ) (ha : 0 < a) (base : HalfOpenLatticeBox 2)
      (work : Fin N → HalfOpenLatticeBox 2)
      (T : ∀ j, BoundaryTransfer P M (a := a) (work j).finsetCells)
      {ι : Type} (carrierIndex : Fin N → Finset ι) (origin : Fin N → ι → Site 2)
      (sizes : Fin N → ι → Box 2) (occupied : ∀ t i, Finset (Offset (sizes t i))) (D : ℕ),
      0 < N → C ≤ a →
      (Set.univ : Set (Fin N)).PairwiseDisjoint (fun j => (work j).finsetCells) →
      (∀ t, StageGeometry C base (carrierIndex t)
        (fun i => macroGridBox (origin t i) a (sizes t i)) (work t)) →
      (∀ t j, (C : ℤ) ≤ (work t).upper j - (work t).lower j) →
      (∀ t, (Finset.univ.erase t).biUnion (fun j => (stagePacket T t.val j).footprints) =
        (carrierIndex t).biUnion (fun i => (occupied t i).biUnion
          (fun o => (macroCellBox (origin t i) a o).finsetCells))) →
      (∀ t j, j ∈ Finset.univ.erase t → ∀ u ∈ (stagePacket T t.val j).anchors,
        (stagePacket T t.val j).height u ≤ (T t).duration) →
      (∀ t, 0 < (T t).duration ∧ (T t).duration ≤ D) →
      ∃ input output : Boundary a,
        IsFamilyBoundary Finset.univ (fun j => (T j).dense) input ∧
        IsFamilyBoundary Finset.univ (fun j => (T j).sparse) output ∧
        ∀ start : ℤ, ∃ U : Boundary a,
          PositiveBoundaryStage P base.finsetCells input U ∅ start (∑ j : Fin N, (T j).duration) ∧
          PhaseMatched (M : ℕ) U output ∧
          (M : ℕ) ∣ (∑ j : Fin N, (T j).duration) ∧
          0 < (∑ j : Fin N, (T j).duration) ∧ (∑ j : Fin N, (T j).duration) ≤ N * D := by
  obtain ⟨Ce, hCe, hextend⟩ := exists_extend_macro_transfer_uniform_threshold hP
  obtain ⟨Cj, hchain⟩ := ProtectedRelationLayout.exists_bounded_positive_trace_uniform_threshold hP
  let C := max Ce Cj
  have heC : Ce ≤ C := Nat.le_max_left _ _
  have hjC : Cj ≤ C := Nat.le_max_right _ _
  refine ⟨C, hCe.trans_le heC, ?_⟩
  intro M hM N a ha base work T ι carrierIndex origin sizes occupied D hN hCa hWork hG hWidth hRepresentation hHeight hDuration
  have hpacketSub (t : ℕ) (j : Fin N) : (stagePacket T t j).footprints ⊆ (work j).finsetCells := by
    unfold stagePacket
    split
    · obtain ⟨U, hU, _⟩ := (T j).gather 0
      exact footprints_subset hU.inputFits
    · obtain ⟨U, hU, _⟩ := (T j).disperse 0
      exact footprints_subset hU.inputFits
  have hpacketDisjoint (t : ℕ) :
      ((Finset.univ : Finset (Fin N)) : Set (Fin N)).PairwiseDisjoint (fun j => (stagePacket T t j).footprints) := by
    intro i _ j _ hne
    exact (hWork (Set.mem_univ i) (Set.mem_univ j) hne).mono (hpacketSub t i) (hpacketSub t j)
  have hposeExists (t : ℕ) : ∃ S : Boundary a, IsFamilyBoundary Finset.univ (stagePacket T t) S :=
    exists_familyBoundary ha Finset.univ (stagePacket T t) (hpacketDisjoint t)
  choose pose hpose using hposeExists
  have hwaitingExists (t : Fin N) :
      ∃ S : Boundary a, IsFamilyBoundary (Finset.univ.erase t) (stagePacket T t.val) S :=
    exists_familyBoundary ha (Finset.univ.erase t) (stagePacket T t.val)
      (fun i hi j hj hne => hpacketDisjoint t.val (Finset.mem_univ _) (Finset.mem_univ _) hne)
  choose waiting hwaiting using hwaitingExists
  have hstages (t : Fin N) (start : ℤ) : ∃ U : Boundary a,
      PositiveBoundaryStage P base.finsetCells (pose t.val) U ∅ start (T t).duration ∧
      PhaseMatched (M : ℕ) U (pose (t.val + 1)) := by
    have hfoot : (waiting t).footprints = (carrierIndex t).biUnion
        (fun i => (occupied t i).biUnion (fun o => (macroCellBox (origin t i) a o).finsetCells)) :=
      (hwaiting t).footprints.trans (hRepresentation t)
    have hheight : ∀ u ∈ (waiting t).anchors, (waiting t).height u ≤ (T t).duration := by
      intro u hu
      rw [(hwaiting t).anchors] at hu
      obtain ⟨j, hj, hu⟩ := Finset.mem_biUnion.mp hu
      rw [(hwaiting t).height j hj u hu]
      exact hHeight t j hj u hu
    obtain ⟨hwd, hws, A, hAd, hAs, hAt⟩ := hextend M hM base (work t) (carrierIndex t)
      (origin t) (sizes t) (occupied t) a ha (waiting t) (T t) ((hG t).mono heC)
      (fun j => (show (Ce : ℤ) ≤ C by exact_mod_cast heC).trans (hWidth t j))
      (heC.trans hCa) hfoot hheight
    have hselected : stagePacket T t.val t = (T t).dense := by simp [stagePacket]
    have hselected' : stagePacket T (t.val + 1) t = (T t).sparse := by simp [stagePacket]
    have hbefore : ((waiting t).append (T t).dense hwd).Agrees (pose t.val) := by
      simpa only [hselected] using append_family_agrees (Finset.mem_univ t) (hwaiting t) (hpose t.val)
        (fun _ _ => rfl) (by simpa only [hselected] using hwd)
    have hother (j : Fin N) (hj : j ∈ Finset.univ.erase t) :
        stagePacket T t.val j = stagePacket T (t.val + 1) j := by
      have hne : j.val ≠ t.val := fun he => (Finset.mem_erase.mp hj).1 (Fin.ext he)
      have hiff : j.val < t.val ↔ j.val < t.val + 1 := by omega
      simp only [stagePacket, hiff]
    have hafter : ((waiting t).append (T t).sparse hws).Agrees (pose (t.val + 1)) := by
      simpa only [hselected'] using append_family_agrees (Finset.mem_univ t) (hwaiting t) (hpose (t.val + 1))
        hother (by simpa only [hselected'] using hws)
    obtain ⟨U, hU, hp⟩ := A.disperse start
    rw [hAd, hAt] at hU
    rw [hAs] at hp
    exact ⟨U, ParticleTransportStages.PositiveBoundaryStage.of_agrees hU hbefore ⟨rfl, fun _ _ => rfl⟩,
      hp.trans (hafter.phaseMatched _)⟩
  have hzero : stagePacket T 0 = fun j => (T j).dense := by funext j; simp [stagePacket]
  have hfinish : stagePacket T N = fun j => (T j).sparse := by funext j; simp [stagePacket, j.isLt]
  refine ⟨pose 0, pose N, by simpa only [hzero] using hpose 0,
    by simpa only [hfinish] using hpose N, ?_⟩
  intro start
  let height : ℕ → ℕ := fun j => if hj : j < N then (T ⟨j, hj⟩).duration else 0
  have hlocalStages (t : Fin N) : ∃ U : Boundary a,
      PositiveBoundaryStage P base.finsetCells (pose t.val) U ∅
        (start + (stageOffset height t.val : ℤ)) (T t).duration ∧
      PhaseMatched (M : ℕ) U (pose (t.val + 1)) :=
    hstages t (start + (stageOffset height t.val : ℤ))
  choose out hout hmatch using hlocalStages
  let outputs : ℕ → Boundary a := fun j => if hj : j < N then out ⟨j, hj⟩ else pose N
  have hsum : stageOffset height N = ∑ j : Fin N, (T j).duration := by
    unfold stageOffset
    rw [← Fin.sum_univ_eq_sum_range]
    apply Finset.sum_congr rfl
    intro j _
    simp only [height, dif_pos j.isLt]
  obtain ⟨U, hU, hpU, hbound⟩ := hchain (M : ℕ) hM a base.finsetCells start height pose outputs N D
    (hjC.trans hCa) hN
    (fun j hj => by simpa only [height, dif_pos hj] using (hDuration ⟨j, hj⟩).2)
    (fun j hj => by simpa only [height, dif_pos hj] using (T ⟨j, hj⟩).period)
    (fun j hj => by simpa only [height, outputs, dif_pos hj] using hout ⟨j, hj⟩)
    (fun j hj => by simpa only [outputs, dif_pos hj] using hmatch ⟨j, hj⟩)
  rw [hsum] at hU hbound
  have hpositive : 0 < ∑ j : Fin N, (T j).duration :=
    (hDuration ⟨0, hN⟩).1.trans_le (Finset.single_le_sum (fun j _ => Nat.zero_le (T j).duration) (Finset.mem_univ (⟨0, hN⟩ : Fin N)))
  exact ⟨U, hU, hpU, Finset.dvd_sum (fun j _ => (T j).period), hpositive, hbound⟩


/-! The reverse movie uses the same actual local gather certificates. -/
theorem exists_multi_gather_chain_uniform_threshold {P : Finset (Box 3)} (hP : TwoAxisCondition P) :
    ∃ C : ℕ, 0 < C ∧ ∀ (M : ℕ+), (∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)) →
      ∀ {N : ℕ} (a : ℕ) (ha : 0 < a) (base : HalfOpenLatticeBox 2)
      (work : Fin N → HalfOpenLatticeBox 2)
      (T : ∀ j, BoundaryTransfer P M (a := a) (work j).finsetCells)
      {ι : Type} (carrierIndex : Fin N → Finset ι) (origin : Fin N → ι → Site 2)
      (sizes : Fin N → ι → Box 2) (occupied : ∀ t i, Finset (Offset (sizes t i))) (D : ℕ),
      0 < N → C ≤ a →
      (Set.univ : Set (Fin N)).PairwiseDisjoint (fun j => (work j).finsetCells) →
      (∀ t, StageGeometry C base (carrierIndex t)
        (fun i => macroGridBox (origin t i) a (sizes t i)) (work t)) →
      (∀ t j, (C : ℤ) ≤ (work t).upper j - (work t).lower j) →
      (∀ t, (Finset.univ.erase t).biUnion (fun j => (stagePacket (fun j => reverseTransfer (T j)) t.val j).footprints) =
        (carrierIndex t).biUnion (fun i => (occupied t i).biUnion
          (fun o => (macroCellBox (origin t i) a o).finsetCells))) →
      (∀ t j, j ∈ Finset.univ.erase t → ∀ u ∈ (stagePacket (fun j => reverseTransfer (T j)) t.val j).anchors,
        (stagePacket (fun j => reverseTransfer (T j)) t.val j).height u ≤ (T t).duration) →
      (∀ t, 0 < (T t).duration ∧ (T t).duration ≤ D) →
      ∃ input output : Boundary a,
        IsFamilyBoundary Finset.univ (fun j => (T j).sparse) input ∧
        IsFamilyBoundary Finset.univ (fun j => (T j).dense) output ∧
        ∀ start : ℤ, ∃ U : Boundary a,
          PositiveBoundaryStage P base.finsetCells input U ∅ start (∑ j : Fin N, (T j).duration) ∧
          PhaseMatched (M : ℕ) U output ∧
          (M : ℕ) ∣ (∑ j : Fin N, (T j).duration) ∧
          0 < (∑ j : Fin N, (T j).duration) ∧ (∑ j : Fin N, (T j).duration) ≤ N * D := by
  obtain ⟨C, hC, hdisperse⟩ := exists_multi_disperse_chain_uniform_threshold hP
  refine ⟨C, hC, ?_⟩
  intro M hM N a ha base work T ι carrierIndex origin sizes occupied D hN hCa hWork hG hWidth hRepresentation hHeight hDuration
  exact hdisperse M hM a ha base work (fun j => reverseTransfer (T j)) carrierIndex origin sizes occupied D
    hN hCa hWork hG hWidth hRepresentation hHeight hDuration
end ContinuousRectangleTilings.MultiDenseTransferChain
