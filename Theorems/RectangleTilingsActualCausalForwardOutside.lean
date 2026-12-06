import Theorems.RectangleTilingsCausalOutsideWaiting
import Theorems.RectangleTilingsCausalOutsidePrefix

/-! Construct the actual forward suffix successively. Only genuine
event cells need a new local construction, while every intervening
gap derives positivity from the last selected cell. -/

set_option autoImplicit false
set_option maxHeartbeats 6800000
noncomputable section

namespace ContinuousRectangleTilings.ScheduledMovieRealization

open ProjectedArray OutsideCellBatch
open scoped Classical

variable {ι : Type} [DecidableEq ι] {P : Finset (Box 4)} {A : HalfOpenLatticeBox 4}
  {I : Finset ι} {B : ι → HalfOpenLatticeBox 4} {movie : Fin 4} {M : ℕ+}
  {kind : ι → DirectionalHoleKind movie} {bottom top length gap countBound maxWidth expansion a K : ℕ}
  {S : ScheduledDirectionalMovie P A I B movie M kind bottom top length gap countBound maxWidth expansion a K}
  (W : ScheduledMovieRealization S)

theorem exists_causalForwardBatches_of_actual_events (F : S.ForwardEventChronology)
    (hLength : 0 < length) (hCollar : 0 < S.recodingHeight)
    (minimum bound clearance : ℕ)
    (hGeom : ∀ p ∈ I, DirectionalHoleAdmissible A (B p) movie M minimum bound clearance (kind p))
    (hSep : (I : Set ι).Pairwise fun p q => (B p).SeparatedBy (B q) (clearance : ℤ))
    (hZero : finiteRegionCharge P (A.finsetCells \ W.rawPhysical) = 0)
    (hM : ∀ R ∈ P, (R movie : ℕ) ∣ (M : ℕ)) {scale : ℕ}
    (initial : ArrayBoundary P movie scale)
    (batchGood : ∀ k : Fin F.timeline.count,
      OutsideCellBatch F.timeline movie (projectedLatticeBox A movie).finsetCells k → Prop)
    (stateGood : ℕ → ArrayBoundary P movie scale → Prop) (hInitialGood : stateGood 0 initial)
    (hGapBatch : ∀ k : Fin F.timeline.count, F.tag k.val = none → batchGood k (empty k))
    (hGapState : ∀ (k : Fin F.timeline.count) (held : ArrayBoundary P movie scale),
      F.tag k.val = none → stateGood k.val held → stateGood (k.val + 1) held) :
    let C := F.timeline
    let base := (projectedLatticeBox A movie).finsetCells
    let valid (k : Fin C.count) (D : OutsideCellBatch C movie base k) (after : ArrayBoundary P movie scale) :=
      (F.tag k.val = none → D.count = 0) ∧ D.StrictAtRight ∧ batchGood k D ∧ stateGood (k.val + 1) after
    (∀ (D : ∀ k : Fin C.count, OutsideCellBatch C movie base k)
      (state : ℕ → ArrayBoundary P movie scale) (k : Fin C.count) (c : ↥S.forwardEvents),
      F.tag k.val = some c → state 0 = initial → stateGood k.val (state k.val) →
      (∀ j : Fin C.count, j.val < k.val → valid j (D j) (state (j.val + 1)) ∧
        CellPositive W.wrappedPhysical (priorFootprint D j.val) (D j) (state j.val) (state (j.val + 1))) →
      ∃ batch : OutsideCellBatch C movie base k, ∃ after : ArrayBoundary P movie scale,
        batch.StrictAtRight ∧ batchGood k batch ∧ stateGood (k.val + 1) after ∧
        CellPositive W.wrappedPhysical (priorFootprint D k.val) batch (state k.val) after) →
    ∃ (D : ∀ k : Fin C.count, OutsideCellBatch C movie base k)
      (state : ℕ → ArrayBoundary P movie scale),
      state 0 = initial ∧ ∀ k : Fin C.count, valid k (D k) (state (k.val + 1)) ∧
        CellPositive W.wrappedPhysical (priorFootprint D k.val) (D k) (state k.val) (state (k.val + 1)) := by
  intro C base valid buildEvent
  refine OutsideCellBatch.exists_causalBatches_of_taggedEvents F.tag W.wrappedPhysical initial hM
    (fun k hzero h => (not_lt_of_ge hzero.le ((F.gap_previous k.val k.isLt h).1)).elim) ?_ batchGood stateGood
    hInitialGood hGapBatch hGapState buildEvent
  intro k hGap
  obtain ⟨V, hAt, hRead⟩ := W.forwardSuffix_gap_inventory F k.val k.isLt hGap hLength hCollar
    minimum bound clearance hGeom hSep hZero
  rw [hAt]
  exact hRead

end ContinuousRectangleTilings.ScheduledMovieRealization
