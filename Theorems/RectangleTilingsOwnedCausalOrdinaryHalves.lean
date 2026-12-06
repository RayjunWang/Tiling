import Theorems.RectangleTilingsOwnedBankOrdinaryRecoding
import Theorems.RectangleTilingsCausalOrdinaryArrayState
import Theorems.RectangleTilingsActualCausalForwardOutside
import Theorems.RectangleTilingsActualCausalBackwardOutside

/-! Actual ordinary event constructors compose along the two independently
oriented outside clocks, using only already certified cells as history. -/
set_option autoImplicit false
set_option maxHeartbeats 9900000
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
  (cap : ArrayBoundary P movie scale)

theorem exists_ownedCausalForwardOrdinaryHalf (F : S.ForwardEventChronology)
    (address : Fin F.timeline.count × Fin ports ↪ τ)
    (stock : PeriodicMovieClip M movie → Prop) (terminalWidth inset : ℕ)
    (owner : ↥S.forwardEvents → Finset (Site 4))
    (hLength : 0 < length) (hCollar : 0 < S.recodingHeight)
    (minimum bound clearance : ℕ)
    (hGeom : ∀ p ∈ I, DirectionalHoleAdmissible A (B p) movie M minimum bound clearance (kind p))
    (hSep : (I : Set ι).Pairwise fun p q => (B p).SeparatedBy (B q) (clearance : ℤ))
    (hZero : finiteRegionCharge P (A.finsetCells \ W.rawPhysical) = 0)
    (hM : ∀ R ∈ P, (R movie : ℕ) ∣ (M : ℕ))
    (hInitial : Nonempty (CausalOrdinaryArrayState room false mesh arrayGap slotsPerBirth arraysPerSlot cap 0 cap)) :
    let C := F.timeline
    let base := (projectedLatticeBox A movie).finsetCells
    let physical := W.wrappedPhysical
    let batchGood (k : Fin C.count) (D : OutsideCellBatch C movie base k) :=
      Nonempty (OwnedBankCell (P := P) L address stock terminalWidth inset W.wrappedPhysical ((F.tag k.val).elim ∅ owner) D)
    let stateGood (k : ℕ) (A' : ArrayBoundary P movie scale) :=
      Nonempty (CausalOrdinaryArrayState room false mesh arrayGap slotsPerBirth arraysPerSlot cap k A')
    let valid (k : Fin C.count) (D : OutsideCellBatch C movie base k) (after : ArrayBoundary P movie scale) :=
      (F.tag k.val = none → D.count = 0) ∧ D.StrictAtRight ∧ batchGood k D ∧ stateGood (k.val + 1) after
    (∀ (D : ∀ k : Fin C.count, OutsideCellBatch C movie base k)
      (state : ℕ → ArrayBoundary P movie scale) (k : Fin C.count) (c : ↥S.forwardEvents),
      F.tag k.val = some c → state 0 = cap → stateGood k.val (state k.val) →
      (∀ j : Fin C.count, j.val < k.val → valid j (D j) (state (j.val + 1)) ∧
        CellPositive physical (priorFootprint D j.val) (D j) (state j.val) (state (j.val + 1))) →
      ∃ batch : OutsideCellBatch C movie base k, ∃ after : ArrayBoundary P movie scale,
        batch.StrictAtRight ∧ batchGood k batch ∧ stateGood (k.val + 1) after ∧
        CellPositive physical (priorFootprint D k.val) batch (state k.val) after) →
    ∃ (D : ∀ k : Fin C.count, OutsideCellBatch C movie base k)
      (state : ℕ → ArrayBoundary P movie scale),
      state 0 = cap ∧ ∀ k : Fin C.count, valid k (D k) (state (k.val + 1)) ∧
        CellPositive physical (priorFootprint D k.val) (D k) (state k.val) (state (k.val + 1)) := by
  intro C base physical batchGood stateGood valid build
  apply W.exists_causalForwardBatches_of_actual_events F hLength hCollar minimum bound clearance
    hGeom hSep hZero hM cap batchGood stateGood hInitial _ _ build
  · intro k hk
    simpa only [batchGood, hk, Option.elim_none] using
      (show Nonempty (OwnedBankCell (P := P) L address stock terminalWidth inset W.wrappedPhysical ∅ (OutsideCellBatch.empty k)) from
        ⟨OwnedBankCell.empty L address stock terminalWidth inset W.wrappedPhysical k⟩)
  · rintro k held _ ⟨X⟩
    exact ⟨X.wait⟩

theorem exists_ownedCausalBackwardOrdinaryHalf (F : S.BackwardEventChronology)
    (address : Fin F.timeline.count × Fin ports ↪ τ)
    (stock : PeriodicMovieClip M movie → Prop) (terminalWidth inset : ℕ)
    (owner : ↥S.backwardEvents → Finset (Site 4))
    (hLength : 0 < length) (hCollar : 0 < S.recodingHeight)
    (minimum bound clearance : ℕ)
    (hGeom : ∀ p ∈ I, DirectionalHoleAdmissible A (B p) movie M minimum bound clearance (kind p))
    (hSep : (I : Set ι).Pairwise fun p q => (B p).SeparatedBy (B q) (clearance : ℤ))
    (hZero : finiteRegionCharge P (A.finsetCells \ W.rawPhysical) = 0)
    (hM : ∀ R ∈ P, (R movie : ℕ) ∣ (M : ℕ)) (capLanes : Finset (Site 3))
    (hLanes : capLanes ⊆ (projectedLatticeBox A movie).finsetCells)
    (hInitial : Nonempty (CausalOrdinaryArrayState room true mesh arrayGap slotsPerBirth arraysPerSlot cap 0 cap)) :
    let C := F.timeline
    let base := (projectedLatticeBox A movie).finsetCells
    let physical := reflectRegion movie 0 W.wrappedPhysical ∪
      extrudedRegion movie (-S.finalOutsideCut) C.height capLanes
    let batchGood (k : Fin C.count) (D : OutsideCellBatch C movie base k) :=
      Nonempty (OwnedBankCell (P := P) L address stock terminalWidth inset (reflectRegion movie 0 W.wrappedPhysical) ((F.tag k.val).elim ∅ (fun c => reflectRegion movie 0 (owner c))) D)
    let stateGood (k : ℕ) (A' : ArrayBoundary P movie scale) :=
      Nonempty (CausalOrdinaryArrayState room true mesh arrayGap slotsPerBirth arraysPerSlot cap k A')
    let valid (k : Fin C.count) (D : OutsideCellBatch C movie base k) (after : ArrayBoundary P movie scale) :=
      (F.tag k.val = none → D.count = 0) ∧ D.StrictAtRight ∧ batchGood k D ∧ stateGood (k.val + 1) after
    (∀ (D : ∀ k : Fin C.count, OutsideCellBatch C movie base k)
      (state : ℕ → ArrayBoundary P movie scale) (k : Fin C.count) (c : ↥S.backwardEvents),
      F.tag k.val = some c → state 0 = cap → stateGood k.val (state k.val) →
      (∀ j : Fin C.count, j.val < k.val → valid j (D j) (state (j.val + 1)) ∧
        CellPositive physical (priorFootprint D j.val) (D j) (state j.val) (state (j.val + 1))) →
      ∃ batch : OutsideCellBatch C movie base k, ∃ after : ArrayBoundary P movie scale,
        batch.StrictAtRight ∧ batchGood k batch ∧ stateGood (k.val + 1) after ∧
        CellPositive physical (priorFootprint D k.val) batch (state k.val) after) →
    ∃ (D : ∀ k : Fin C.count, OutsideCellBatch C movie base k)
      (state : ℕ → ArrayBoundary P movie scale),
      state 0 = cap ∧ ∀ k : Fin C.count, valid k (D k) (state (k.val + 1)) ∧
        CellPositive physical (priorFootprint D k.val) (D k) (state k.val) (state (k.val + 1)) := by
  intro C base physical batchGood stateGood valid build
  apply W.exists_causalBackwardBatches_of_actual_events F hLength hCollar minimum bound clearance
    hGeom hSep hZero hM cap capLanes hLanes batchGood stateGood hInitial _ _ build
  · intro k hk
    simpa only [batchGood, hk, Option.elim_none] using
      (show Nonempty (OwnedBankCell (P := P) L address stock terminalWidth inset (reflectRegion movie 0 W.wrappedPhysical) ∅ (OutsideCellBatch.empty k)) from
        ⟨OwnedBankCell.empty L address stock terminalWidth inset (reflectRegion movie 0 W.wrappedPhysical) k⟩)
  · rintro k held _ ⟨X⟩
    exact ⟨X.wait⟩

end ContinuousRectangleTilings.ScheduledMovieRealization
