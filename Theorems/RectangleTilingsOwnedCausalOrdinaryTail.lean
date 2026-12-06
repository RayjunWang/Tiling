import Theorems.RectangleTilingsOwnedCausalOrdinaryHalves
import Theorems.RectangleTilingsActualCausalBackwardTail

/-! The remaining right cells keep their indices in the original
chronology, including the ordinary arrays born in an attached cap. -/
set_option autoImplicit false
set_option maxHeartbeats 10800000
noncomputable section

namespace ContinuousRectangleTilings.ScheduledMovieRealization

open ProjectedArray OutsideCellBatch
open scoped Classical

variable {ι τ κ : Type} [DecidableEq ι] {P : Finset (Box 4)} {A : HalfOpenLatticeBox 4}
  {I : Finset ι} {B : ι → HalfOpenLatticeBox 4} {movie : Fin 4} {M bankMesh : ℕ+}
  {kind : ι → DirectionalHoleKind movie} {bottom top length gap countBound maxWidth expansion a K : ℕ}
  {S : ScheduledDirectionalMovie P A I B movie M kind bottom top length gap countBound maxWidth expansion a K}
  (W : ScheduledMovieRealization S)
  {keys : Finset τ} {J : Finset κ} {O : κ → HalfOpenLatticeBox 3}
  {phase : Site 3} {side bankGap bankMargin ports : ℕ}
  (L : PreselectedTransverseLanes bankMesh phase (projectedLatticeBox A movie) keys J O side bankGap bankMargin)
  {events mesh arrayGap slotsPerBirth arraysPerSlot scale : ℕ}
  (room : MovieEndpointTag M events → HalfOpenLatticeBox 3)
  (cap initial : ArrayBoundary P movie scale)

theorem exists_ownedCausalBackwardOrdinaryTail (F : S.BackwardEventChronology) (n : ℕ)
    (hn : n ≤ F.timeline.count)
    (address : Fin (F.timeline.drop n hn).count × Fin ports ↪ τ)
    (stock : PeriodicMovieClip M movie → Prop) (terminalWidth inset : ℕ)
    (owner : ↥S.backwardEvents → Finset (Site 4))
    (hLength : 0 < length) (hCollar : 0 < S.recodingHeight)
    (minimum bound clearance : ℕ)
    (hGeom : ∀ p ∈ I, DirectionalHoleAdmissible A (B p) movie M minimum bound clearance (kind p))
    (hSep : (I : Set ι).Pairwise fun p q => (B p).SeparatedBy (B q) (clearance : ℤ))
    (hZero : finiteRegionCharge P (A.finsetCells \ W.rawPhysical) = 0)
    (hM : ∀ R ∈ P, (R movie : ℕ) ∣ (M : ℕ))
    (capWorld seedWorld : Finset (Site 4)) (capLanes : Finset (Site 3))
    (hInitial : Nonempty (CausalOrdinaryArrayState room true mesh arrayGap slotsPerBirth arraysPerSlot cap n initial)) :
    let T := F.timeline
    let C := T.drop n hn
    let base := (projectedLatticeBox A movie).finsetCells
    let raw := reflectRegion movie 0 W.wrappedPhysical
    let physical := raw ∪ capWorld
    let tag (k : ℕ) := F.tag (n + k)
    (∀ (lo : ℤ) (height : ℕ), T.cut n ≤ lo → lo + (height : ℤ) ≤ -(S.time.lo + (length : ℤ)) →
      maskedMovieSlice movie (lo - 1) capWorld base = capLanes ∧
      capWorld ∩ extrudedRegion movie lo height base = extrudedRegion movie lo height capLanes) →
    RightEdgeStageSource M base seedWorld initial (T.cut n) →
    maskedMovieSlice movie (T.cut n - 1) seedWorld base =
      maskedMovieSlice movie (T.cut n - 1) physical base →
    let batchGood (k : Fin C.count) (D : OutsideCellBatch C movie base k) :=
      Nonempty (OwnedBankCell (P := P) L address stock terminalWidth inset raw
        ((tag k.val).elim ∅ (fun c => reflectRegion movie 0 (owner c))) D)
    let stateGood (k : ℕ) (A' : ArrayBoundary P movie scale) :=
      Nonempty (CausalOrdinaryArrayState room true mesh arrayGap slotsPerBirth arraysPerSlot cap (n + k) A')
    let valid (k : Fin C.count) (D : OutsideCellBatch C movie base k) (after : ArrayBoundary P movie scale) :=
      (tag k.val = none → D.count = 0) ∧ D.StrictAtRight ∧ batchGood k D ∧ stateGood (k.val + 1) after
    (∀ (D : ∀ k : Fin C.count, OutsideCellBatch C movie base k)
      (state : ℕ → ArrayBoundary P movie scale) (k : Fin C.count) (c : ↥S.backwardEvents),
      tag k.val = some c → state 0 = initial → stateGood k.val (state k.val) →
      (∀ j : Fin C.count, j.val < k.val → valid j (D j) (state (j.val + 1)) ∧
        CellPositive physical (priorFootprint D j.val) (D j) (state j.val) (state (j.val + 1))) →
      ∃ batch : OutsideCellBatch C movie base k, ∃ after : ArrayBoundary P movie scale,
        batch.StrictAtRight ∧ batchGood k batch ∧ stateGood (k.val + 1) after ∧
        CellPositive physical (priorFootprint D k.val) batch (state k.val) after) →
    ∃ (D : ∀ k : Fin C.count, OutsideCellBatch C movie base k)
      (state : ℕ → ArrayBoundary P movie scale),
      state 0 = initial ∧ ∀ k : Fin C.count, valid k (D k) (state (k.val + 1)) ∧
        CellPositive physical (priorFootprint D k.val) (D k) (state k.val) (state (k.val + 1)) := by
  intro T C base raw physical tag hCap hSeed hMatch batchGood stateGood valid build
  apply W.exists_causalBackwardTail_of_actual_events F n hn hLength hCollar minimum bound clearance
    hGeom hSep hZero hM initial capWorld seedWorld capLanes hCap hSeed hMatch batchGood stateGood _ _ _ build
  · simpa only [stateGood, Nat.add_zero] using hInitial
  · intro k hk
    change Nonempty (OwnedBankCell (P := P) L address stock terminalWidth inset raw
      ((tag k.val).elim ∅ (fun c => reflectRegion movie 0 (owner c))) (OutsideCellBatch.empty k))
    change tag k.val = none at hk
    rw [hk]
    exact ⟨OwnedBankCell.empty L address stock terminalWidth inset raw k⟩
  · rintro k held _ ⟨X⟩
    exact ⟨X.wait⟩

end ContinuousRectangleTilings.ScheduledMovieRealization
