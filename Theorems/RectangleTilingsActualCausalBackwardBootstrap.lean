import Theorems.RectangleTilingsCausalOutsidePrefix
import Theorems.RectangleTilingsCausalOutsideCollectorRetiming
import Theorems.RectangleTilingsScheduledOutsideArrayBalance
import Theorems.RectangleTilingsBoundaryReflection

/-! The actual upper prefix, with its stable earlier parked lanes, joins
the inward causal suffix. Its exact reflected world is the center-facing
right source family, after retiming the suffix to the collector. -/

set_option autoImplicit false
set_option maxHeartbeats 11500000
noncomputable section

namespace ContinuousRectangleTilings.ScheduledMovieRealization

open ProjectedArray OutsideCellBatch
open scoped Classical

variable {ι : Type} [DecidableEq ι] {P : Finset (Box 4)} {A : HalfOpenLatticeBox 4}
  {I : Finset ι} {B : ι → HalfOpenLatticeBox 4} {movie : Fin 4} {M : ℕ+}
  {kind : ι → DirectionalHoleKind movie} {bottom top length gap countBound maxWidth expansion a K : ℕ}
  {S : ScheduledDirectionalMovie P A I B movie M kind bottom top length gap countBound maxWidth expansion a K}
  (W : ScheduledMovieRealization S)

theorem wholeBackward_from_actualUpperPrefix {scale : ℕ} {start seam : ℤ}
    (C : LiteralMovieChronology start (-S.outsideStart) M) (hSeam : start = -seam)
    (D : ∀ k : Fin C.count, OutsideCellBatch C movie (projectedLatticeBox A movie).finsetCells k)
    (state : ℕ → ArrayBoundary P movie scale)
    {α : Type} (E : Finset α) (capX capY : α → StraightMovieBridge M movie)
    (Y : Key D → StraightMovieBridge M movie)
    (hOut : ∀ p, (Y p).outgoing = (parkedAt D p).outgoing)
    (hArrive : ∀ p, -S.outsideStart ≤ (Y p).arrival)
    (hM : ∀ T ∈ P, (T movie : ℕ) ∣ (M : ℕ))
    (capInput : ArrayBoundary P movie scale) (capHeight : ℕ)
    (hPhase : capInput.PhaseMatched M ((state 0).waitingDual M))
    (hCapEnd : seam + (capHeight : ℤ) = A.upper movie) :
    let base := (projectedLatticeBox A movie).finsetCells
    let capWorld := E.biUnion fun p => (capX p).cells ∪ (capY p).cells
    let physical := reflectRegion movie 0 W.wrappedPhysical ∪ capWorld
    let rightKeys := E.disjSum (Finset.univ : Finset (Key D))
    let XR := Sum.elim (fun p => (capX p).reflect 0) (fun p => (originalAt D p).reflect 0)
    let YR := Sum.elim (fun p => (capY p).reflect 0) (fun p => (Y p).reflect 0)
    let streams := rightKeys.biUnion fun p => (XR p).cells ∪ (YR p).cells
    (∀ k : Fin C.count, CellPositive physical (priorFootprint D k.val) (D k) (state k.val) (state (k.val + 1))) →
    PositiveArrayStage base capInput (ArrayBoundary.empty P movie scale)
      ((W.wrappedPhysical ∪ reflectRegion movie 0 capWorld) ∩ extrudedRegion movie seam capHeight base)
      seam capHeight →
    ∃ input : ArrayBoundary P movie scale,
      input.PhaseMatched M ((state C.count).waitingDual M) ∧
      PositiveArrayStage base input (ArrayBoundary.empty P movie scale)
        ((W.wrappedPhysical ∪ streams) ∩ extrudedRegion movie S.outsideStart S.rightHeight base)
        S.outsideStart S.rightHeight := by
  intro base capWorld physical rightKeys XR YR streams hCells hPrefix
  have hReflection : reflectRegion movie 0 physical = W.wrappedPhysical ∪ reflectRegion movie 0 capWorld := by
    simp only [physical, reflectRegion_union, reflectRegion_involutive]
  have hPrefix' : PositiveArrayStage base capInput (ArrayBoundary.empty P movie scale)
      (reflectRegion movie 0 physical ∩ extrudedRegion movie (-start) capHeight base) (-start) capHeight := by
    simpa only [hSeam, neg_neg, hReflection] using hPrefix
  obtain ⟨input, hInput, hStage⟩ :=
    append_reflected_outerCap D physical state hM hCells capHeight capInput hPhase hPrefix'
  have hHeight : C.height + capHeight = S.rightHeight := by
    have hc := C.height_cast
    have hRight := S.rightHeight_end
    omega
  simp only [neg_neg, hHeight] at hStage
  have hClock : -A.upper movie + (S.rightHeight : ℤ) = -S.outsideStart := by
    have h := S.rightHeight_end
    omega
  have hRetimed := withCollectorArrivals_before D Y hOut hArrive physical
    (-A.upper movie) S.rightHeight hClock.le
  have hInter (U V : Finset (Site 4)) :
      reflectRegion movie 0 (U ∩ V) = reflectRegion movie 0 U ∩ reflectRegion movie 0 V := by
    ext u
    simp only [mem_reflectRegion, Finset.mem_inter]
  have hSlab : reflectRegion movie 0 (extrudedRegion movie (-A.upper movie) S.rightHeight base) =
      extrudedRegion movie S.outsideStart S.rightHeight base := by
    rw [reflectRegion_movie_extruded, hClock, zero_sub, neg_neg]
  have hRetimedReflect := congrArg (reflectRegion movie 0) hRetimed
  rw [hInter, hInter, hSlab] at hRetimedReflect
  rw [← hRetimedReflect] at hStage
  have hStreams : streams = reflectRegion movie 0 (capWorld ∪
      Finset.univ.biUnion fun p : Key D => (originalAt D p).cells ∪ (Y p).cells) := by
    rw [reflectRegion_union, reflectRegion_biUnion, reflectRegion_biUnion]
    ext u
    simp only [streams, rightKeys, Finset.mem_biUnion, Finset.mem_disjSum,
      Finset.mem_union, Finset.mem_univ, true_and, reflectRegion_union, ← StraightMovieBridge.reflect_cells]
    constructor
    · rintro ⟨p, (⟨q, hq, rfl⟩ | ⟨q, rfl⟩), hu⟩
      · exact Or.inl ⟨q, hq, hu⟩
      · exact Or.inr ⟨q, hu⟩
    · rintro (⟨q, hq, hu⟩ | ⟨q, hu⟩)
      · exact ⟨Sum.inl q, Or.inl ⟨q, hq, rfl⟩, hu⟩
      · exact ⟨Sum.inr q, Or.inr ⟨q, rfl⟩, hu⟩
  have hWorld : reflectRegion movie 0 (fullWorld (withCollectorArrivals D Y hOut hArrive) physical) =
      W.wrappedPhysical ∪ streams := by
    rw [hStreams, ← reflectRegion_involutive movie 0 W.wrappedPhysical, ← reflectRegion_union]
    congr 1
    change (reflectRegion movie 0 W.wrappedPhysical ∪ capWorld) ∪
        (Finset.univ.biUnion fun p : Key D => (originalAt D p).cells ∪ (Y p).cells) =
      reflectRegion movie 0 W.wrappedPhysical ∪
        (capWorld ∪ Finset.univ.biUnion fun p : Key D => (originalAt D p).cells ∪ (Y p).cells)
    exact Finset.union_assoc _ _ _
  rw [hWorld] at hStage
  exact ⟨input, hInput, hStage⟩

end ContinuousRectangleTilings.ScheduledMovieRealization
