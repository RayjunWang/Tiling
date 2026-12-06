import Theorems.RectangleTilingsCausalOutsideWaiting
import Theorems.RectangleTilingsBackwardSuffixGapReadback
import Theorems.RectangleTilingsMovieSubchronology
import Theorems.RectangleTilingsInitialParkedWorld

/-! A cap joined to its adjacent event has already processed a prefix
of the right-hand chronology. The remaining cells keep that exact
physical clock and use the preceding genuine parking seed. -/

set_option autoImplicit false
set_option maxHeartbeats 8400000
noncomputable section

namespace ContinuousRectangleTilings.ScheduledMovieRealization

open ProjectedArray OutsideCellBatch
open scoped Classical

variable {ι : Type} [DecidableEq ι] {P : Finset (Box 4)} {A : HalfOpenLatticeBox 4}
  {I : Finset ι} {B : ι → HalfOpenLatticeBox 4} {movie : Fin 4} {M : ℕ+}
  {kind : ι → DirectionalHoleKind movie} {bottom top length gap countBound maxWidth expansion a K : ℕ}
  {S : ScheduledDirectionalMovie P A I B movie M kind bottom top length gap countBound maxWidth expansion a K}
  (W : ScheduledMovieRealization S)

theorem exists_causalBackwardTail_of_actual_events
    (F : S.BackwardEventChronology) (n : ℕ) (hn : n ≤ F.timeline.count)
    (hLength : 0 < length) (hCollar : 0 < S.recodingHeight)
    (minimum bound clearance : ℕ)
    (hGeom : ∀ p ∈ I, DirectionalHoleAdmissible A (B p) movie M minimum bound clearance (kind p))
    (hSep : (I : Set ι).Pairwise fun p q => (B p).SeparatedBy (B q) (clearance : ℤ))
    (hZero : finiteRegionCharge P (A.finsetCells \ W.rawPhysical) = 0)
    (hM : ∀ R ∈ P, (R movie : ℕ) ∣ (M : ℕ)) {scale : ℕ}
    (initial : ArrayBoundary P movie scale) (capWorld seedWorld : Finset (Site 4)) (capLanes : Finset (Site 3)) :
    let T := F.timeline
    let C := T.drop n hn
    let base := (projectedLatticeBox A movie).finsetCells
    let physical := reflectRegion movie 0 W.wrappedPhysical ∪ capWorld
    let tag (k : ℕ) := F.tag (n + k)
    (∀ (lo : ℤ) (height : ℕ), T.cut n ≤ lo → lo + (height : ℤ) ≤ -(S.time.lo + (length : ℤ)) →
      maskedMovieSlice movie (lo - 1) capWorld base = capLanes ∧
      capWorld ∩ extrudedRegion movie lo height base = extrudedRegion movie lo height capLanes) →
    RightEdgeStageSource M base seedWorld initial (T.cut n) →
    maskedMovieSlice movie (T.cut n - 1) seedWorld base =
      maskedMovieSlice movie (T.cut n - 1) physical base →
    ∀ (batchGood : ∀ k : Fin C.count, OutsideCellBatch C movie base k → Prop)
      (stateGood : ℕ → ArrayBoundary P movie scale → Prop),
    stateGood 0 initial →
    (∀ k : Fin C.count, tag k.val = none → batchGood k (empty k)) →
    (∀ (k : Fin C.count) (held : ArrayBoundary P movie scale),
      tag k.val = none → stateGood k.val held → stateGood (k.val + 1) held) →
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
  intro T C base physical tag hCap hSeed hMatch batchGood stateGood hInitialGood hGapBatch hGapState valid buildEvent
  have hStationary (k : Fin C.count) (hGap : tag k.val = none) :
      physical ∩ slit (movie := movie) (base := base) (C := C) k.val =
        extrudedRegion movie (C.cell k.val).lower (C.cell k.val).width
          (maskedMovieSlice movie ((C.cell k.val).lower - 1) physical base) := by
    have hCell := T.drop_cell n hn k.val k.isLt
    have hIndex : n + k.val < T.count := by have h := k.isLt; change k.val < T.count - n at h; omega
    obtain ⟨old, _, hSlice, hNative⟩ := W.backwardSuffix_gap_inventory F (n + k.val) hIndex hGap
      hLength hCollar minimum bound clearance hGeom hSep hZero
    let V := C.cell k.val
    let z := V.lower - 1
    have hEnd : V.lower + (V.width : ℤ) = V.upper := by have h := V.width_cast; omega
    obtain ⟨hCapSlice, hCapClip⟩ := hCap V.lower V.width (C.cell_bounds k.isLt).1
      (hEnd.symm ▸ (C.cell_bounds k.isLt).2)
    have hAt : maskedMovieSlice movie z physical base = old ∪ capLanes := by
      have hUnion : projectedRegionSlice movie z physical =
          projectedRegionSlice movie z (reflectRegion movie 0 W.wrappedPhysical) ∪
            projectedRegionSlice movie z capWorld := by
        ext u
        simp only [physical, mem_projectedRegionSlice, Finset.mem_union]
      unfold maskedMovieSlice
      rw [hUnion, Finset.union_inter_distrib_right]
      change maskedMovieSlice movie z (reflectRegion movie 0 W.wrappedPhysical) base ∪
        maskedMovieSlice movie z capWorld base = _
      rw [show z = (T.cell (n + k.val)).lower - 1 from congrArg (fun e => e.lower - 1) hCell, hSlice,
        ← hCell]
      exact congrArg (fun U => old ∪ U) hCapSlice
    change (reflectRegion movie 0 W.wrappedPhysical ∪ capWorld) ∩
        extrudedRegion movie V.lower V.width base =
      extrudedRegion movie V.lower V.width (maskedMovieSlice movie z physical base)
    rw [Finset.union_inter_distrib_right, hCapClip, hAt]
    have hNative' : reflectRegion movie 0 W.wrappedPhysical ∩ extrudedRegion movie V.lower V.width base =
        extrudedRegion movie V.lower V.width old := by
      have he : V = F.timeline.cell (n + k.val) := hCell
      rw [he]
      exact hNative
    rw [hNative']
    ext u
    simp only [Finset.mem_union, mem_extrudedRegion]
    tauto
  refine OutsideCellBatch.exists_causalBatches_of_taggedEvents tag physical initial hM ?_ hStationary
    batchGood stateGood hInitialGood hGapBatch hGapState buildEvent
  intro k hk hGap
  have hStart : (C.cell k.val).lower = T.cut n := by
    rw [C.cell_lower k.isLt, hk, C.origin]
  have hFirstSeed : RightEdgeStageSource M base seedWorld initial (C.cell k.val).lower := hStart.symm ▸ hSeed
  apply CellPositive.wait k physical seedWorld ∅ initial hM hFirstSeed
  have hWorld : cellWorld physical ∅ (empty (movie := movie) (base := base) k) = physical := by
    unfold cellWorld
    change physical ∪ (extrudedRegion movie _ _ (∅ : Finset (Site 3)) ∪
      (Finset.univ : Finset (Fin 0)).biUnion _) = physical
    simp [extrudedRegion]
  rw [← hStart] at hMatch
  rw [hWorld, hStationary k hGap, hMatch]

end ContinuousRectangleTilings.ScheduledMovieRealization
