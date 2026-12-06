import Theorems.RectangleTilingsRightEdgeStageSources
import Theorems.RectangleTilingsPrefixArrayHistory

/-! Finite composition of the actual forward events and their derived
waiting cells.  Only original event stages and their genuine final
parking/streamless certificates are inputs; waiting stages and their
literal physical masks are proved internally.
-/

set_option autoImplicit false
set_option maxHeartbeats 11000000
noncomputable section

namespace ContinuousRectangleTilings

open ProjectedArray
open scoped Classical BigOperators

namespace ScheduledDirectionalMovie.ForwardEventChronology

variable {ι : Type} [DecidableEq ι] {P : Finset (Box 4)} {A : HalfOpenLatticeBox 4}
  {I : Finset ι} {B : ι → HalfOpenLatticeBox 4} {movie : Fin 4} {M : ℕ+}
  {kind : ι → DirectionalHoleKind movie} {bottom top length gap countBound maxWidth expansion a K : ℕ}
  {S : ScheduledDirectionalMovie P A I B movie M kind bottom top length gap countBound maxWidth expansion a K}
  (F : S.ForwardEventChronology)

def bornAt {scale : ℕ} (emitted : ↥S.forwardEvents → ArrayBoundary P movie scale)
    (k : Fin F.timeline.count) : ArrayBoundary P movie scale :=
  (F.tag k.val).elim (ArrayBoundary.empty P movie scale) emitted

theorem exists_originalPrefixHistory {scale : ℕ}
    (emitted : ↥S.forwardEvents → ArrayBoundary P movie scale) (hScale : 0 < scale)
    (hApart : Pairwise fun c d => Disjoint (emitted c).footprintSupport (emitted d).footprintSupport) :
    Nonempty (PrefixArrayHistory (ArrayBoundary.empty P movie scale) (F.bornAt emitted)) := by
  apply exists_prefixArrayHistory _ _ hScale
  · intro k
    simp [ArrayBoundary.footprintSupport, ArrayBoundary.empty]
  · intro k l hne
    cases hk : F.tag k.val with
    | none => simp [bornAt, hk, ArrayBoundary.footprintSupport, ArrayBoundary.empty]
    | some c =>
        cases hl : F.tag l.val with
        | none => simp [bornAt, hl, ArrayBoundary.footprintSupport, ArrayBoundary.empty]
        | some d =>
            have hcd : c ≠ d := by
              intro he
              subst d
              have hEq := ((F.tag_read k.val k.isLt c).mp hk).trans ((F.tag_read l.val l.isLt c).mp hl).symm
              exact hne (Fin.ext (F.timeline.cell_index_of_lower_eq k.isLt l.isLt (congrArg EventInterval.lower hEq)))
            simpa only [bornAt, hk, hl, Option.elim_some] using hApart hcd

end ScheduledDirectionalMovie.ForwardEventChronology

namespace ScheduledMovieRealization

variable {ι : Type} [DecidableEq ι] {P : Finset (Box 4)} {A : HalfOpenLatticeBox 4}
  {I : Finset ι} {B : ι → HalfOpenLatticeBox 4} {movie : Fin 4} {M : ℕ+}
  {kind : ι → DirectionalHoleKind movie} {bottom top length gap countBound maxWidth expansion a K : ℕ}
  {S : ScheduledDirectionalMovie P A I B movie M kind bottom top length gap countBound maxWidth expansion a K}
  (W : ScheduledMovieRealization S)

structure ForwardEventCellCertificate {scale : ℕ} (F : S.ForwardEventChronology)
    (emitted : ↥S.forwardEvents → ArrayBoundary P movie scale)
    (history : PrefixArrayHistory (ArrayBoundary.empty P movie scale) (F.bornAt emitted))
    (world : Finset (Site 4)) (k : Fin F.timeline.count) where
  input : ArrayBoundary P movie scale
  output : ArrayBoundary P movie scale
  input_phase : input.PhaseMatched M (history.state k.val)
  output_phase : output.PhaseMatched M (history.state (k.val + 1))
  stage : PositiveArrayStage (projectedLatticeBox A movie).finsetCells input output
    (world ∩ extrudedRegion movie (F.timeline.cell k.val).lower (F.timeline.cell k.val).width
      (projectedLatticeBox A movie).finsetCells)
    (F.timeline.cell k.val).lower (F.timeline.cell k.val).width
  right_source : RightEdgeStageSource M (projectedLatticeBox A movie).finsetCells world
    (history.state (k.val + 1)) (F.timeline.cell k.val).upper

theorem compose_actualForwardSuffix
    (F : S.ForwardEventChronology) (hLength : 0 < length) (hCollar : 0 < S.recodingHeight)
    (minimum bound clearance : ℕ)
    (hGeom : ∀ p ∈ I, DirectionalHoleAdmissible A (B p) movie M minimum bound clearance (kind p))
    (hSep : (I : Set ι).Pairwise fun p q => (B p).SeparatedBy (B q) (clearance : ℤ))
    (hZero : finiteRegionCharge P (A.finsetCells \ W.rawPhysical) = 0)
    {κ : Type} (J : Finset κ) (born : κ → Fin F.timeline.count) (X Y : κ → StraightMovieBridge M movie)
    (hBirth : ∀ p ∈ J, ∃ c, F.tag (born p).val = some c)
    (hInput : ∀ p ∈ J, (F.timeline.cell (born p).val).lower ≤ (X p).outgoing.start ∧
      (X p).arrival + ((X p).arrivalWidth : ℤ) < (F.timeline.cell (born p).val).upper)
    (hPark : ∀ p ∈ J, (F.timeline.cell (born p).val).lower ≤ (Y p).outgoing.start ∧
      (Y p).outgoing.start < (F.timeline.cell (born p).val).upper ∧
      (Y p).cut ≤ (F.timeline.cell (born p).val).upper ∧ S.time.lo ≤ (Y p).arrival)
    (hLane : ∀ p ∈ J, (Y p).outgoing.footprint.finsetCells ⊆ (projectedLatticeBox A movie).finsetCells)
    {scale : ℕ} (emitted : ↥S.forwardEvents → ArrayBoundary P movie scale)
    (history : PrefixArrayHistory (ArrayBoundary.empty P movie scale) (F.bornAt emitted))
    (hM : ∀ R ∈ P, (R movie : ℕ) ∣ (M : ℕ)) :
    let world := W.wrappedPhysical ∪ J.biUnion (fun p => (X p).cells ∪ (Y p).cells)
    (∀ k : Fin F.timeline.count, ∀ c : ↥S.forwardEvents, F.tag k.val = some c →
      Nonempty (ForwardEventCellCertificate F emitted history world k)) →
    ∃ output : ArrayBoundary P movie scale,
      output.PhaseMatched M (history.state F.timeline.count) ∧
      output.carriers = (history.state F.timeline.count).carriers ∧
      output.footprintSupport = (history.state F.timeline.count).footprintSupport ∧
      PositiveArrayStage (projectedLatticeBox A movie).finsetCells (ArrayBoundary.empty P movie scale) output
        (world ∩ extrudedRegion movie S.initialOutsideCut F.timeline.height (projectedLatticeBox A movie).finsetCells)
        S.initialOutsideCut F.timeline.height := by
  intro world hEvent
  let C := F.timeline
  let base := (projectedLatticeBox A movie).finsetCells
  have cells (k : ℕ) (hk : k < C.count) :
      ∃ a b : ArrayBoundary P movie scale,
        a.PhaseMatched M (history.state k) ∧ b.PhaseMatched M (history.state (k + 1)) ∧
        PositiveArrayStage base a b
          (world ∩ extrudedRegion movie (C.cell k).lower (C.cell k).width base) (C.cell k).lower (C.cell k).width := by
    cases ht : F.tag k with
    | some c =>
        obtain ⟨D⟩ := hEvent ⟨k, hk⟩ c ht
        exact ⟨D.input, D.output, D.input_phase, D.output_phase, D.stage⟩
    | none =>
        obtain ⟨hkPos, c, hc⟩ := F.gap_previous k hk ht
        have hj : k - 1 < C.count := by omega
        obtain ⟨D⟩ := hEvent ⟨k - 1, hj⟩ c hc
        have hNext : k - 1 + 1 = k := by omega
        have hEnd : (C.cell (k - 1)).upper = (C.cell k).lower := by
          have h := C.cell_next (k := k - 1) (by omega)
          rwa [hNext] at h
        have hSeed := D.right_source.projected_seed
        dsimp only at hSeed
        rw [hNext, hEnd] at hSeed
        obtain ⟨hPhysical, hHeld, hPositive⟩ := hSeed
        have hRead := W.forwardSuffix_gap_world_readback F k hk ht hLength hCollar minimum bound clearance
          hGeom hSep hZero J born X Y hBirth hInput hPark hLane
        have hBirthEmpty : F.bornAt emitted (⟨k, hk⟩ : Fin C.count) = ArrayBoundary.empty P movie scale := by
          simp [ScheduledDirectionalMovie.ForwardEventChronology.bornAt, ht]
        have hCarriers : (history.state (k + 1)).carriers = (history.state k).carriers := by
          rw [history.next_carriers hk, hBirthEmpty]
          simp only [ArrayBoundary.empty, Finset.union_empty]
        have hSame : (history.state k).PhaseMatched M (history.state (k + 1)) :=
          ⟨hCarriers.symm, fun p _ => (history.height_coherent k (k + 1) p) ▸ Nat.ModEq.refl _⟩
        let held := (history.state k).periodicRepresentative M
        have hIn : held.PhaseMatched M (history.state k) :=
          ArrayBoundary.phaseMatched_symm ((history.state k).periodicRepresentative_phase M)
        have hStage : PositiveArrayStage base held held
            (extrudedRegion movie (C.cell k).lower (C.cell k).width
              (maskedMovieSlice movie ((C.cell k).lower - 1) world base)) (C.cell k).lower (C.cell k).width := by
          apply PositiveArrayStage.constantInventory_of_projected_tiling M held base _ _ _ hM
            (C.cell_width_dvd hk) hPhysical
          · intro p hp
            refine ⟨(Nat.mod_lt _ M.pos).le.trans (Nat.le_of_dvd ?_ (C.cell_width_dvd hk)), ?_⟩
            · have ht := C.cell_positive hk
              have hw := (C.cell k).width_cast
              omega
            · intro x hx
              exact hHeld (Finset.mem_biUnion.mpr ⟨p, hp, hx⟩)
          · simpa only [ArrayBoundary.periodicRepresentative_footprintSupport] using hPositive
        rw [← hRead] at hStage
        exact ⟨held, held, hIn, ArrayBoundary.phaseMatched_trans hIn hSame, hStage⟩
  by_cases hCount : C.count = 0
  · have hHeight : C.height = 0 := by simp [LiteralMovieChronology.height, hCount]
    have hPhase : (ArrayBoundary.empty P movie scale).PhaseMatched M (history.state C.count) := by
      have heState : history.state C.count = history.state 0 := congrArg history.state hCount
      rw [heState]
      exact ArrayBoundary.phaseMatched_symm (history.initial_phase M)
    refine ⟨ArrayBoundary.empty P movie scale, hPhase, hPhase.1, hPhase.footprintSupport_eq, ?_⟩
    rw [hHeight]
    have hReserve : world ∩ extrudedRegion movie S.initialOutsideCut 0 base = ∅ := by simp [extrudedRegion]
    rw [hReserve]
    refine ⟨by simp [ArrayBoundary.Fits, ArrayBoundary.empty], by simp [ArrayBoundary.Fits, ArrayBoundary.empty],
      by simp, by simp [ArrayBoundary.below, ArrayBoundary.above, ArrayBoundary.empty, arrayInputPrefix, arrayOutputTail],
      by simp, ?_⟩
    simpa [extrudedRegion, ArrayBoundary.below, ArrayBoundary.above, ArrayBoundary.empty, arrayInputPrefix, arrayOutputTail]
      using FiniteRegionTiling.empty P
  have hCountPos : 0 < C.count := Nat.pos_of_ne_zero hCount
  have allCells (k : ℕ) : ∃ a b : ArrayBoundary P movie scale, k < C.count →
      a.PhaseMatched M (history.state k) ∧ b.PhaseMatched M (history.state (k + 1)) ∧
      PositiveArrayStage base a b
        (world ∩ extrudedRegion movie (C.cell k).lower (C.cell k).width base) (C.cell k).lower (C.cell k).width := by
    by_cases hk : k < C.count
    · obtain ⟨a, b, ha, hb, hs⟩ := cells k hk
      exact ⟨a, b, fun _ => ⟨ha, hb, hs⟩⟩
    · exact ⟨ArrayBoundary.empty P movie scale, ArrayBoundary.empty P movie scale, fun h => (hk h).elim⟩
  choose input output read using allCells
  let n := C.count - 1
  have hn : n + 1 = C.count := by dsimp only [n]; omega
  let reserve (k : ℕ) := world ∩ extrudedRegion movie (C.cell k).lower (C.cell k).width base
  have hStages (k : ℕ) (hk : k ≤ n) : PositiveArrayStage base (input k) (output k) (reserve k)
      (C.cell k).lower (C.cell k).width := (read k (by omega)).2.2
  have hJoin (k : ℕ) (hk : k < n) : (output k).PhaseMatched M (input (k + 1)) :=
    ArrayBoundary.phaseMatched_trans (read k (by omega)).2.1
      (ArrayBoundary.phaseMatched_symm (read (k + 1) (by omega)).1)
  obtain ⟨_, hWhole⟩ := PositiveArrayStage.concat_periodic (M : ℕ) hM
    (fun k => (C.cell k).lower) (fun k => (C.cell k).width) input output reserve n hStages
    (fun k hk => C.cell_width_dvd (by omega))
    (fun k hk => by
      have hw := (C.cell k).width_cast
      rw [C.cell_next (by omega)] at hw
      change (C.cell (k + 1)).lower = (C.cell k).lower + ((C.cell k).width : ℤ)
      omega) hJoin
  let elapsed := (Finset.range n).sum (fun k => (C.cell k).width)
  have hElapsed : (M : ℕ) ∣ elapsed := Finset.dvd_sum fun k hk => C.cell_width_dvd (by
    have h := Finset.mem_range.mp hk
    omega)
  have hOutput := ((read n (by omega)).2.1).shiftHeight_left hElapsed
  rw [hn] at hOutput
  have hStart : (C.cell 0).lower = S.initialOutsideCut := (C.cell_lower hCountPos).trans C.origin
  have hReserve := C.physicalReserve_biUnion movie base world
  change (Finset.range C.count).biUnion reserve = _ at hReserve
  rw [hn, hStart, hReserve] at hWhole
  change PositiveArrayStage base (input 0) ((output n).shiftHeight elapsed)
    (world ∩ extrudedRegion movie S.initialOutsideCut C.height base) S.initialOutsideCut C.height at hWhole
  have hInputEmpty := ArrayBoundary.phaseMatched_trans (read 0 hCountPos).1 (history.initial_phase M)
  have hBelow : (input 0).below S.initialOutsideCut = (ArrayBoundary.empty P movie scale).below S.initialOutsideCut := by
    simp [ArrayBoundary.below, arrayInputPrefix, hInputEmpty.1, ArrayBoundary.empty]
  refine ⟨(output n).shiftHeight elapsed, hOutput, hOutput.1, hOutput.footprintSupport_eq, ?_⟩
  refine ⟨by simp [ArrayBoundary.Fits, ArrayBoundary.empty], hWhole.outputFits, hWhole.reserveSubset, ?_, ?_, ?_⟩
  · simpa only [← hBelow] using hWhole.boundaryDisjoint
  · simpa only [← hBelow] using hWhole.reserveDisjoint
  · simpa only [← hBelow] using hWhole.positive

end ScheduledMovieRealization

end ContinuousRectangleTilings
