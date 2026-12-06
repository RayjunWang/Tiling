import Theorems.RectangleTilingsActualBottomBootstrap
import Theorems.RectangleTilingsActualForwardEventChronology
import Theorems.RectangleTilingsCausalOutsidePrefix
import Theorems.RectangleTilingsCausalOutsideCollectorRetiming

/-! The genuine bottom prefix and all causally chosen forward cells meet
the collector in the exact world of their retimed original bridges. -/

set_option autoImplicit false
set_option maxHeartbeats 9000000
noncomputable section

namespace ContinuousRectangleTilings.ScheduledMovieRealization

open ProjectedArray OutsideCellBatch
open scoped Classical

variable {ι : Type} [DecidableEq ι] {P : Finset (Box 4)} {A : HalfOpenLatticeBox 4}
  {I : Finset ι} {B : ι → HalfOpenLatticeBox 4} {movie : Fin 4} {M : ℕ+}
  {kind : ι → DirectionalHoleKind movie} {bottom top length gap countBound maxWidth expansion a K : ℕ}
  {S : ScheduledDirectionalMovie P A I B movie M kind bottom top length gap countBound maxWidth expansion a K}
  (W : ScheduledMovieRealization S)

theorem wholeForward_from_actualBottomBootstrap {scale : ℕ} (F : S.ForwardEventChronology)
    (D : ∀ k : Fin F.timeline.count, OutsideCellBatch F.timeline movie (projectedLatticeBox A movie).finsetCells k)
    (state : ℕ → ArrayBoundary P movie scale)
    (hInitial : state 0 = ArrayBoundary.empty P movie scale)
    (hCells : ∀ k : Fin F.timeline.count,
      CellPositive W.wrappedPhysical (priorFootprint D k.val) (D k) (state k.val) (state (k.val + 1)))
    (Y : Key D → StraightMovieBridge M movie)
    (hOut : ∀ p, (Y p).outgoing = (parkedAt D p).outgoing)
    (hArrive : ∀ p, S.time.lo ≤ (Y p).arrival)
    (hM : ∀ T ∈ P, (T movie : ℕ) ∣ (M : ℕ)) (hBottom : (M : ℕ) ∣ bottom) :
    let base := (projectedLatticeBox A movie).finsetCells
    let streams := Finset.univ.biUnion fun p : Key D => (originalAt D p).cells ∪ (Y p).cells
    PositiveArrayStage base (ArrayBoundary.empty P movie scale) (ArrayBoundary.empty P movie scale)
      (W.wrappedPhysical ∩ extrudedRegion movie (A.lower movie) (bottom + S.initialOutsideWidth) base)
      (A.lower movie) (bottom + S.initialOutsideWidth) →
    ∃ output : ArrayBoundary P movie scale,
      output.PhaseMatched M (state F.timeline.count) ∧
      PositiveArrayStage base (ArrayBoundary.empty P movie scale) output
        ((W.wrappedPhysical ∪ streams) ∩ extrudedRegion movie (A.lower movie) S.leftHeight base)
        (A.lower movie) S.leftHeight := by
  intro base streams hCap
  let height := bottom + S.initialOutsideWidth
  have hEnd : A.lower movie + (height : ℤ) = S.initialOutsideCut := by
    dsimp only [height]
    rw [Nat.cast_add, S.initialOutsideWidth_cast]
    ring
  have hWhole : height + F.timeline.height = S.leftHeight := by
    have hF := F.timeline.height_cast
    have hL := S.leftHeight_end
    omega
  have hInitialPhase : (ArrayBoundary.empty P movie scale).PhaseMatched M (state 0) := by
    rw [hInitial]
    exact ⟨rfl, fun _ _ => Nat.ModEq.refl _⟩
  obtain ⟨output, hPhase, hStage⟩ := append_outerPrefix D W.wrappedPhysical state hM hCells
    (A.lower movie) height (ArrayBoundary.empty P movie scale) (ArrayBoundary.empty P movie scale) hEnd
    (Nat.dvd_add hBottom S.initialOutsideWidth_dvd) hInitialPhase hCap
  rw [hWhole] at hStage
  rw [← withCollectorArrivals_before D Y hOut hArrive W.wrappedPhysical
    (A.lower movie) S.leftHeight S.leftHeight_end.le] at hStage
  exact ⟨output, hPhase, hStage⟩

end ContinuousRectangleTilings.ScheduledMovieRealization
