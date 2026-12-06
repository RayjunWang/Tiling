import Theorems.RectangleTilingsCausalOutsideWaiting
import Theorems.RectangleTilingsBackwardSuffixGapReadback

/-! Earlier cap parks are the literal stationary columns of the inward
right-hand movie. Later ordinary gaps reuse the previous actual stage. -/

set_option autoImplicit false
set_option maxHeartbeats 7800000
noncomputable section

namespace ContinuousRectangleTilings.ScheduledMovieRealization

open ProjectedArray OutsideCellBatch
open scoped Classical

variable {ι : Type} [DecidableEq ι] {P : Finset (Box 4)} {A : HalfOpenLatticeBox 4}
  {I : Finset ι} {B : ι → HalfOpenLatticeBox 4} {movie : Fin 4} {M : ℕ+}
  {kind : ι → DirectionalHoleKind movie} {bottom top length gap countBound maxWidth expansion a K : ℕ}
  {S : ScheduledDirectionalMovie P A I B movie M kind bottom top length gap countBound maxWidth expansion a K}
  (W : ScheduledMovieRealization S)

theorem exists_causalBackwardBatches_of_actual_events (F : S.BackwardEventChronology)
    (hLength : 0 < length) (hCollar : 0 < S.recodingHeight)
    (minimum bound clearance : ℕ)
    (hGeom : ∀ p ∈ I, DirectionalHoleAdmissible A (B p) movie M minimum bound clearance (kind p))
    (hSep : (I : Set ι).Pairwise fun p q => (B p).SeparatedBy (B q) (clearance : ℤ))
    (hZero : finiteRegionCharge P (A.finsetCells \ W.rawPhysical) = 0)
    (hM : ∀ R ∈ P, (R movie : ℕ) ∣ (M : ℕ)) {scale : ℕ}
    (initial : ArrayBoundary P movie scale) (capLanes : Finset (Site 3))
    (hLanes : capLanes ⊆ (projectedLatticeBox A movie).finsetCells)
    (batchGood : ∀ k : Fin F.timeline.count,
      OutsideCellBatch F.timeline movie (projectedLatticeBox A movie).finsetCells k → Prop)
    (stateGood : ℕ → ArrayBoundary P movie scale → Prop) (hInitialGood : stateGood 0 initial)
    (hGapBatch : ∀ k : Fin F.timeline.count, F.tag k.val = none → batchGood k (empty k))
    (hGapState : ∀ (k : Fin F.timeline.count) (held : ArrayBoundary P movie scale),
      F.tag k.val = none → stateGood k.val held → stateGood (k.val + 1) held) :
    let C := F.timeline
    let base := (projectedLatticeBox A movie).finsetCells
    let physical := reflectRegion movie 0 W.wrappedPhysical ∪
      extrudedRegion movie (-S.finalOutsideCut) C.height capLanes
    let valid (k : Fin C.count) (D : OutsideCellBatch C movie base k) (after : ArrayBoundary P movie scale) :=
      (F.tag k.val = none → D.count = 0) ∧ D.StrictAtRight ∧ batchGood k D ∧ stateGood (k.val + 1) after
    (∀ (D : ∀ k : Fin C.count, OutsideCellBatch C movie base k)
      (state : ℕ → ArrayBoundary P movie scale) (k : Fin C.count) (c : ↥S.backwardEvents),
      F.tag k.val = some c → state 0 = initial → stateGood k.val (state k.val) →
      (∀ j : Fin C.count, j.val < k.val → valid j (D j) (state (j.val + 1)) ∧
        CellPositive physical (priorFootprint D j.val) (D j) (state j.val) (state (j.val + 1))) →
      ∃ batch : OutsideCellBatch C movie base k, ∃ after : ArrayBoundary P movie scale,
        batch.StrictAtRight ∧ batchGood k batch ∧ stateGood (k.val + 1) after ∧
          CellPositive physical (priorFootprint D k.val) batch (state k.val) after) →
    ∃ (D : ∀ k : Fin C.count, OutsideCellBatch C movie base k)
      (state : ℕ → ArrayBoundary P movie scale),
      state 0 = initial ∧ ∀ k : Fin C.count, valid k (D k) (state (k.val + 1)) ∧
        CellPositive physical (priorFootprint D k.val) (D k) (state k.val) (state (k.val + 1)) := by
  intro C base physical valid buildEvent
  refine OutsideCellBatch.exists_causalBatches_of_taggedEvents F.tag physical initial hM
    (fun k hzero h => (not_lt_of_ge hzero.le ((F.gap_previous k.val k.isLt h).1)).elim) ?_ batchGood stateGood
    hInitialGood hGapBatch hGapState buildEvent
  intro k hGap
  obtain ⟨old, _, hAt, hRead⟩ := W.backwardSuffix_gap_inventory F k.val k.isLt hGap hLength hCollar
    minimum bound clearance hGeom hSep hZero
  let V := C.cell k.val
  let z := V.lower - 1
  let cap := extrudedRegion movie (-S.finalOutsideCut) C.height capLanes
  have hBefore : -S.finalOutsideCut ≤ z := by
    have hk := (F.gap_previous k.val k.isLt hGap).1
    have h0 := C.increasing 0 (hk.trans k.isLt)
    have hMono := C.cut_mono hk k.isLt.le
    have hLo := C.cell_lower k.isLt
    rw [C.origin] at h0
    change -S.finalOutsideCut < C.cut 1 at h0
    change C.cut 1 ≤ C.cut k.val at hMono
    dsimp only [z, V]
    omega
  have hEnd : V.lower + (V.width : ℤ) = V.upper := by
    have h := V.width_cast
    omega
  have hFinish : V.upper ≤ -S.finalOutsideCut + (C.height : ℤ) := by
    have h := (C.cell_bounds k.isLt).2
    have hh := C.height_cast
    change V.upper ≤ -(S.time.lo + (length : ℤ)) at h
    omega
  have hZ : z < -S.finalOutsideCut + (C.height : ℤ) := by
    have h := V.ordered
    dsimp only [z]
    omega
  have hCapSlice : projectedRegionSlice movie z cap = capLanes := by
    ext u
    exact (mem_projectedRegionSlice_extrudedRegion movie (-S.finalOutsideCut) z C.height capLanes u).trans
      (and_iff_right ⟨hBefore, hZ⟩)
  have hSlice : maskedMovieSlice movie z physical base = old ∪ capLanes := by
    have hUnion : projectedRegionSlice movie z physical =
        projectedRegionSlice movie z (reflectRegion movie 0 W.wrappedPhysical) ∪ projectedRegionSlice movie z cap := by
      ext u
      simp only [physical, cap, mem_projectedRegionSlice, Finset.mem_union]
    unfold maskedMovieSlice
    rw [hUnion, hCapSlice, Finset.union_inter_distrib_right, Finset.inter_eq_left.mpr hLanes]
    exact congrArg (fun X => X ∪ capLanes) hAt
  have hCap : cap ∩ slit (movie := movie) (base := base) (C := C) k.val =
      extrudedRegion movie V.lower V.width capLanes := by
    ext u
    have hh : (C.cell k.val).lower + ((C.cell k.val).width : ℤ) = (C.cell k.val).upper := hEnd
    simp only [cap, slit, Finset.mem_inter, mem_extrudedRegion, hEnd, hh]
    change _ ∧ (V.lower ≤ u movie ∧ u movie < V.upper ∧ _) ↔
      V.lower ≤ u movie ∧ u movie < V.upper ∧ _
    constructor
    · rintro ⟨⟨_, _, hc⟩, hl, hu, _⟩
      exact ⟨hl, hu, hc⟩
    · rintro ⟨hl, hu, hc⟩
      exact ⟨⟨by dsimp only [z] at hBefore; omega, hu.trans_le hFinish, hc⟩, hl, hu, hLanes hc⟩
  change (reflectRegion movie 0 W.wrappedPhysical ∪ cap) ∩
    slit (movie := movie) (base := base) (C := C) k.val =
      extrudedRegion movie V.lower V.width (maskedMovieSlice movie z physical base)
  rw [Finset.union_inter_distrib_right, hCap, hSlice]
  change (reflectRegion movie 0 W.wrappedPhysical ∩ extrudedRegion movie V.lower V.width base) ∪
      extrudedRegion movie V.lower V.width capLanes = _
  rw [hRead]
  ext u
  simp only [Finset.mem_union, mem_extrudedRegion]
  tauto

end ContinuousRectangleTilings.ScheduledMovieRealization
