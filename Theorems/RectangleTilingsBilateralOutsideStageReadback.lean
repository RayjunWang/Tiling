import Theorems.RectangleTilingsCausalOutsideFamilyCollectorSlots
import Theorems.RectangleTilingsRegisteredLiteralMachineCollars
import Theorems.RectangleTilingsScheduledOutsideArrayBalance

/-! The complete forward and backward worlds have the same outside
reserves when their opposite-side channel family is added. -/

set_option autoImplicit false
set_option maxHeartbeats 6200000
noncomputable section

namespace ContinuousRectangleTilings.StraightMovieBridge

theorem cells_subset_ambientBox
    {M : ℕ+} {movie : Fin 4} (X : StraightMovieBridge M movie) (A : HalfOpenLatticeBox 4)
    (hStart : A.lower movie ≤ X.outgoing.start) (hEnd : X.arrival + (X.arrivalWidth : ℤ) ≤ A.upper movie)
    (hBase : X.outgoing.footprint.finsetCells ⊆ (projectedLatticeBox A movie).finsetCells) :
    X.cells ⊆ A.finsetCells := by
  intro u hu
  obtain ⟨hl, hh, hb⟩ := (X.mem_cells_iff_interval u).mp hu
  apply (A.mem_finsetCells_iff u).mpr
  intro j
  by_cases hj : j = movie
  · subst j
    exact ⟨hStart.trans hl, hh.trans_le hEnd⟩
  · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hj
    exact ((projectedLatticeBox A movie).mem_finsetCells_iff _).mp (hBase hb) k

theorem reflect_cells_subset_ambientBox
    {M : ℕ+} {movie : Fin 4} (X : StraightMovieBridge M movie) (A : HalfOpenLatticeBox 4)
    (hStart : -A.upper movie ≤ X.outgoing.start) (hEnd : X.arrival + (X.arrivalWidth : ℤ) ≤ -A.lower movie)
    (hBase : X.outgoing.footprint.finsetCells ⊆ (projectedLatticeBox A movie).finsetCells) :
    (X.reflect 0).cells ⊆ A.finsetCells := by
  apply (X.reflect 0).cells_subset_ambientBox A _ _ hBase
  · change A.lower movie ≤ 0 - (X.arrival + (X.arrivalWidth : ℤ))
    omega
  · change 0 - X.cut + (X.outgoing.width : ℤ) ≤ A.upper movie
    unfold StraightMovieBridge.cut
    omega

end ContinuousRectangleTilings.StraightMovieBridge

namespace ContinuousRectangleTilings.ProjectedArray.OutsideCellBatch

open scoped Classical

theorem collector_original_and_parked_cuts
    {M : ℕ+} {movie : Fin 4} {start finish : ℤ}
    {C : LiteralMovieChronology start finish M} {base : Finset (Site 3)}
    (D : ∀ k : Fin C.count, OutsideCellBatch C movie base k)
    (Y : Key D → StraightMovieBridge M movie)
    (hOut : ∀ p, (Y p).outgoing = (parkedAt D p).outgoing) (p : Key D) :
    (originalAt D p).arrival + ((originalAt D p).arrivalWidth : ℤ) ≤ finish ∧ (Y p).cut ≤ finish := by
  have hb := (C.cell_bounds p.1.isLt).2
  refine ⟨((D p.1).original_end p.2).trans hb, ?_⟩
  rw [StraightMovieBridge.cut, hOut p]
  exact ((D p.1).parked_cut p.2).trans hb

theorem collector_reflected_cuts
    {M : ℕ+} {movie : Fin 4} {start finish : ℤ}
    {C : LiteralMovieChronology start finish M} {base : Finset (Site 3)}
    (D : ∀ k : Fin C.count, OutsideCellBatch C movie base k)
    (Y : Key D → StraightMovieBridge M movie)
    (hOut : ∀ p, (Y p).outgoing = (parkedAt D p).outgoing) (p : Key D) :
    -finish ≤ ((originalAt D p).reflect 0).outgoing.start ∧ -finish ≤ ((Y p).reflect 0).arrival := by
  obtain ⟨hx, hy⟩ := collector_original_and_parked_cuts D Y hOut p
  change -finish ≤ 0 - ((originalAt D p).arrival + ((originalAt D p).arrivalWidth : ℤ)) ∧
    -finish ≤ 0 - (Y p).cut
  exact ⟨by omega, by omega⟩

theorem reflect_channels
    {α : Type} {M : ℕ+} {movie : Fin 4} {P : Finset (Box 4)}
    (J : Finset α) (X Y : α → StraightMovieBridge M movie)
    (hPositive : ∀ p ∈ J, FiniteRegionTiling P ((X p).cells ∪ (Y p).cells))
    (hPair : (J : Set α).PairwiseDisjoint fun p => (X p).cells ∪ (Y p).cells) :
    (∀ p ∈ J, FiniteRegionTiling P (((X p).reflect 0).cells ∪ ((Y p).reflect 0).cells)) ∧
    (J : Set α).PairwiseDisjoint fun p => ((X p).reflect 0).cells ∪ ((Y p).reflect 0).cells := by
  have hReflect (p : α) : ((X p).reflect 0).cells ∪ ((Y p).reflect 0).cells =
    reflectRegion movie 0 ((X p).cells ∪ (Y p).cells) := by
    rw [(X p).reflect_cells, (Y p).reflect_cells]
    ext u
    simp only [mem_reflectRegion, Finset.mem_union]
  refine ⟨fun p hp => (hReflect p).symm ▸ (hPositive p hp).reflect movie 0, ?_⟩
  intro p hp q hq hpq
  change Disjoint (((X p).reflect 0).cells ∪ ((Y p).reflect 0).cells)
    (((X q).reflect 0).cells ∪ ((Y q).reflect 0).cells)
  rw [hReflect p, hReflect q]
  exact reflectRegion_disjoint movie 0 (hPair hp hq hpq)

end ContinuousRectangleTilings.ProjectedArray.OutsideCellBatch

namespace ContinuousRectangleTilings.ScheduledMovieRealization

open ProjectedArray StraightMovieBridge
open scoped Classical

theorem outside_collector_channels_inside
    {ι : Type} [DecidableEq ι] {P : Finset (Box 4)} {A : HalfOpenLatticeBox 4}
    {I : Finset ι} {B : ι → HalfOpenLatticeBox 4} {movie : Fin 4} {M : ℕ+}
    {kind : ι → DirectionalHoleKind movie} {bottom top H middle gap countBound maxWidth expansion a K : ℕ}
    {S : ScheduledDirectionalMovie P A I B movie M kind bottom top (H + middle + H)
      gap countBound maxWidth expansion a K}
    {collar center : ℕ} (T : MachineRecodingTiming M S.time.lo H middle collar center)
    (C : LiteralMovieChronology T.left.upper T.right.lower M)
    {α β : Type} (J : Finset α) (XL YL : α → StraightMovieBridge M movie)
    (E : Finset β) (XR YR : β → StraightMovieBridge M movie)
    (hCount : C.count = 3 * (M : ℕ))
    (hLeft : ∀ p ∈ J, (YL p).arrival = (C.cell (actualCollectorReceive YL p)).lower ∧
      (YL p).arrivalWidth ≤ (C.cell (actualCollectorReceive YL p)).width)
    (hRight : ∀ p ∈ E, (YR p).cut = (C.cell (actualCollectorEmit YR p)).upper ∧
      (YR p).outgoing.width ≤ (C.cell (actualCollectorEmit YR p)).width)
    (hEarly : ∀ p ∈ J, (XL p).arrival + ((XL p).arrivalWidth : ℤ) ≤ S.time.lo)
    (hLate : ∀ p ∈ E, S.outsideStart ≤ (XR p).outgoing.start) :
    let base := (projectedLatticeBox A movie).finsetCells
    (∀ p ∈ J, A.lower movie ≤ (XL p).outgoing.start ∧ A.lower movie ≤ (YL p).outgoing.start ∧
      (XL p).outgoing.footprint.finsetCells ⊆ base ∧ (YL p).outgoing.footprint.finsetCells ⊆ base) →
    (∀ p ∈ E, (XR p).arrival + ((XR p).arrivalWidth : ℤ) ≤ A.upper movie ∧
      (YR p).arrival + ((YR p).arrivalWidth : ℤ) ≤ A.upper movie ∧
      (XR p).outgoing.footprint.finsetCells ⊆ base ∧ (YR p).outgoing.footprint.finsetCells ⊆ base) →
    (∀ p ∈ J, (XL p).cells ∪ (YL p).cells ⊆ A.finsetCells) ∧
    (∀ p ∈ E, (XR p).cells ∪ (YR p).cells ⊆ A.finsetCells) := by
  intro base hBaseL hBaseR
  have hLow : A.lower movie ≤ S.time.lo := by
    have h := S.time.within.1
    omega
  have hHigh : S.outsideStart ≤ A.upper movie := by
    have h := S.time.within.2
    unfold ScheduledDirectionalMovie.outsideStart
    omega
  have hSpan : S.time.lo ≤ S.outsideStart := le_add_of_nonneg_right (Int.natCast_nonneg _)
  have hTLow : S.time.lo ≤ T.left.upper :=
    (T.left_lower.symm ▸ le_add_of_nonneg_right (Int.natCast_nonneg H)).trans T.left.ordered
  have hTHigh : T.right.lower ≤ S.outsideStart := by
    refine T.right.ordered.trans ?_
    rw [T.right_upper]
    unfold ScheduledDirectionalMovie.outsideStart
    push_cast
    omega
  refine ⟨?_, ?_⟩
  · intro p hp
    obtain ⟨hX, hY, hFootX, hFootY⟩ := hBaseL p hp
    have hStop := (forward_bridge_bounds C hCount YL p (hLeft p hp).1 (hLeft p hp).2).2
    exact Finset.union_subset
      ((XL p).cells_subset_ambientBox A hX ((hEarly p hp).trans (hSpan.trans hHigh)) hFootX)
      ((YL p).cells_subset_ambientBox A hY (hStop.trans (hTHigh.trans hHigh)) hFootY)
  · intro p hp
    obtain ⟨hX, hY, hFootX, hFootY⟩ := hBaseR p hp
    have hStart := (backward_bridge_bounds C hCount YR p (hRight p hp).1 (hRight p hp).2).1
    exact Finset.union_subset
      ((XR p).cells_subset_ambientBox A (hLow.trans (hSpan.trans (hLate p hp))) hX hFootX)
      ((YR p).cells_subset_ambientBox A (hLow.trans (hTLow.trans hStart)) hY hFootY)

theorem outside_channel_masks
    {ι : Type} [DecidableEq ι] {P : Finset (Box 4)} {A : HalfOpenLatticeBox 4}
    {I : Finset ι} {B : ι → HalfOpenLatticeBox 4} {movie : Fin 4} {M : ℕ+}
    {kind : ι → DirectionalHoleKind movie} {bottom top H middle gap countBound maxWidth expansion a K : ℕ}
    {S : ScheduledDirectionalMovie P A I B movie M kind bottom top (H + middle + H)
      gap countBound maxWidth expansion a K}
    {collar center : ℕ}
    (T : MachineRecodingTiming M S.time.lo H middle collar center)
    (C : LiteralMovieChronology T.left.upper T.right.lower M)
    {α β : Type} (J : Finset α) (XL YL : α → StraightMovieBridge M movie)
    (E : Finset β) (XR YR : β → StraightMovieBridge M movie)
    (hCount : C.count = 3 * (M : ℕ))
    (hLeft : ∀ p ∈ J, (YL p).arrival = (C.cell (actualCollectorReceive YL p)).lower ∧
      (YL p).arrivalWidth ≤ (C.cell (actualCollectorReceive YL p)).width)
    (hRight : ∀ p ∈ E, (YR p).cut = (C.cell (actualCollectorEmit YR p)).upper ∧
      (YR p).outgoing.width ≤ (C.cell (actualCollectorEmit YR p)).width)
    (hEarly : ∀ p ∈ J, (XL p).arrival + ((XL p).arrivalWidth : ℤ) ≤ S.time.lo)
    (hLate : ∀ p ∈ E, S.outsideStart ≤ (XR p).outgoing.start) :
    let base := (projectedLatticeBox A movie).finsetCells
    let streamL := J.biUnion fun p => (XL p).cells ∪ (YL p).cells
    let streamR := E.biUnion fun p => (XR p).cells ∪ (YR p).cells
    let left := extrudedRegion movie (A.lower movie) S.leftHeight base
    let right := extrudedRegion movie S.outsideStart S.rightHeight base
    (streamL ∪ streamR) ∩ left = streamL ∩ left ∧
    (streamL ∪ streamR) ∩ right = streamR ∩ right := by
  intro base streamL streamR left right
  have hLt : S.time.lo ≤ T.left.upper := by
    exact (T.left_lower.symm ▸ le_add_of_nonneg_right (Int.natCast_nonneg H)).trans T.left.ordered
  have hRt : T.right.lower ≤ S.outsideStart := by
    refine T.right.ordered.trans ?_
    rw [T.right_upper]
    unfold ScheduledDirectionalMovie.outsideStart
    push_cast
    omega
  have hClock : S.time.lo ≤ S.outsideStart := by
    unfold ScheduledDirectionalMovie.outsideStart
    exact le_add_of_nonneg_right (Int.natCast_nonneg _)
  have hLaneL (u : Site 4) (hu : u ∈ streamL) : u movie < S.outsideStart := by
    obtain ⟨p, hp, h⟩ := Finset.mem_biUnion.mp hu
    rcases Finset.mem_union.mp h with hX | hY
    · exact (((XL p).mem_cells_iff_interval u).mp hX).2.1.trans_le ((hEarly p hp).trans hClock)
    · exact (((YL p).mem_cells_iff_interval u).mp hY).2.1.trans_le
        ((forward_bridge_bounds C hCount YL p (hLeft p hp).1 (hLeft p hp).2).2.trans hRt)
  have hLaneR (u : Site 4) (hu : u ∈ streamR) : S.time.lo ≤ u movie := by
    obtain ⟨p, hp, h⟩ := Finset.mem_biUnion.mp hu
    rcases Finset.mem_union.mp h with hX | hY
    · exact (hClock.trans (hLate p hp)).trans (((XR p).mem_cells_iff_interval u).mp hX).1
    · exact (hLt.trans (backward_bridge_bounds C hCount YR p (hRight p hp).1 (hRight p hp).2).1).trans
        (((YR p).mem_cells_iff_interval u).mp hY).1
  have hGoneL : streamR ∩ left = ∅ := by
    apply Finset.eq_empty_of_forall_notMem
    intro u hu
    obtain ⟨hs, ht⟩ := Finset.mem_inter.mp hu
    exact not_lt_of_ge (hLaneR u hs) (S.leftHeight_end ▸ ((mem_extrudedRegion _ _ _ _ u).mp ht).2.1)
  have hGoneR : streamL ∩ right = ∅ := by
    apply Finset.eq_empty_of_forall_notMem
    intro u hu
    obtain ⟨hs, ht⟩ := Finset.mem_inter.mp hu
    exact not_lt_of_ge ((mem_extrudedRegion _ _ _ _ u).mp ht).1 (hLaneL u hs)
  constructor
  · simp only [Finset.union_inter_distrib_right, hGoneL, Finset.union_empty]
  · simp only [Finset.union_inter_distrib_right, hGoneR, Finset.empty_union]

theorem positive_outside_with_both_channel_families
    {ι : Type} [DecidableEq ι] {P : Finset (Box 4)} {A : HalfOpenLatticeBox 4}
    {I : Finset ι} {B : ι → HalfOpenLatticeBox 4} {movie : Fin 4} {M : ℕ+}
    {kind : ι → DirectionalHoleKind movie} {bottom top H middle gap countBound maxWidth expansion a K : ℕ}
    {S : ScheduledDirectionalMovie P A I B movie M kind bottom top (H + middle + H)
      gap countBound maxWidth expansion a K}
    (W : ScheduledMovieRealization S)
    {scale collar center : ℕ} (L R : ArrayBoundary P movie scale)
    (T : MachineRecodingTiming M S.time.lo H middle collar center)
    (C : LiteralMovieChronology T.left.upper T.right.lower M)
    {α β : Type} (J : Finset α) (XL YL : α → StraightMovieBridge M movie)
    (E : Finset β) (XR YR : β → StraightMovieBridge M movie)
    (hCount : C.count = 3 * (M : ℕ))
    (hLeft : ∀ p ∈ J, (YL p).arrival = (C.cell (actualCollectorReceive YL p)).lower ∧
      (YL p).arrivalWidth ≤ (C.cell (actualCollectorReceive YL p)).width)
    (hRight : ∀ p ∈ E, (YR p).cut = (C.cell (actualCollectorEmit YR p)).upper ∧
      (YR p).outgoing.width ≤ (C.cell (actualCollectorEmit YR p)).width)
    (hEarly : ∀ p ∈ J, (XL p).arrival + ((XL p).arrivalWidth : ℤ) ≤ S.time.lo)
    (hLate : ∀ p ∈ E, S.outsideStart ≤ (XR p).outgoing.start) :
    let base := (projectedLatticeBox A movie).finsetCells
    let streamL := J.biUnion fun p => (XL p).cells ∪ (YL p).cells
    let streamR := E.biUnion fun p => (XR p).cells ∪ (YR p).cells
    let left := extrudedRegion movie (A.lower movie) S.leftHeight base
    let right := extrudedRegion movie S.outsideStart S.rightHeight base
    PositiveArrayStage base (ArrayBoundary.empty P movie scale) L
      ((W.wrappedPhysical ∪ streamL) ∩ left) (A.lower movie) S.leftHeight →
    PositiveArrayStage base R (ArrayBoundary.empty P movie scale)
      ((W.wrappedPhysical ∪ streamR) ∩ right) S.outsideStart S.rightHeight →
    PositiveArrayStage base (ArrayBoundary.empty P movie scale) L
      ((W.wrappedPhysical ∪ (streamL ∪ streamR)) ∩ left) (A.lower movie) S.leftHeight ∧
    PositiveArrayStage base R (ArrayBoundary.empty P movie scale)
      ((W.wrappedPhysical ∪ (streamL ∪ streamR)) ∩ right) S.outsideStart S.rightHeight := by
  intro base streamL streamR left right hStageL hStageR
  obtain ⟨hAtLeft, hAtRight⟩ := outside_channel_masks T C J XL YL E XR YR hCount hLeft hRight hEarly hLate
  constructor
  · rw [Finset.union_inter_distrib_right, hAtLeft, ← Finset.union_inter_distrib_right]
    exact hStageL
  · rw [Finset.union_inter_distrib_right, hAtRight, ← Finset.union_inter_distrib_right]
    exact hStageR

end ContinuousRectangleTilings.ScheduledMovieRealization
