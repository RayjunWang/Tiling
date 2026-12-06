import Theorems.RectangleTilingsRealizedOutsideWaitingReadback
import Theorems.RectangleTilingsOuterMovieChronologies

/-! The actual event-and-parking schedule has literal finite left and
right restrictions at the collector. Every inward-facing event remains
a whole cell on its correct side. The zero-length left restriction is
retained honestly when no collector front margin has yet been chosen.
-/

set_option autoImplicit false
set_option maxHeartbeats 6500000
noncomputable section

namespace ContinuousRectangleTilings.ScheduledDirectionalMovie
open scoped Classical

variable {ι : Type} [DecidableEq ι] {P : Finset (Box 4)} {A : HalfOpenLatticeBox 4}
  {I : Finset ι} {B : ι → HalfOpenLatticeBox 4} {movie : Fin 4} {M : ℕ+}
  {kind : ι → DirectionalHoleKind movie} {bottom top length gap countBound maxWidth expansion a K : ℕ}
  (S : ScheduledDirectionalMovie P A I B movie M kind bottom top length gap countBound maxWidth expansion a K)

theorem exists_actualOutsideParkingChronologies (hLength : 0 < length) :
    ∃ T : LiteralMovieChronology (A.lower movie + (bottom : ℤ)) (A.upper movie - (top : ℤ)) M,
    ∃ collector : Fin T.count,
    ∃ left : LiteralMovieChronology (A.lower movie + (bottom : ℤ)) S.time.lo M,
    ∃ right : LiteralMovieChronology (S.time.lo + (length : ℤ)) (A.upper movie - (top : ℤ)) M,
      T.count ≤ 6 * countBound + 3 ∧
      (T.cell collector).lower = S.time.lo ∧ (T.cell collector).upper = S.time.lo + (length : ℤ) ∧
      left.count = collector.val ∧ right.count = T.count - (collector.val + 1) ∧
      left.count + right.count + 1 = T.count ∧
      (∀ j < left.count, left.cell j = T.cell j) ∧
      (∀ j < right.count, right.cell j = T.cell (collector.val + 1 + j)) ∧
      (∀ c ∈ S.clusters, ∃ j < T.count, T.cell j = S.eventParkingSpan c) ∧
      (∀ c ∈ S.clusters, S.towardCollector c = true → ∃ j < left.count, left.cell j = S.eventParkingSpan c) ∧
      (∀ c ∈ S.clusters, S.towardCollector c = false → ∃ j < right.count, right.cell j = S.eventParkingSpan c) ∧
      (A.lower movie + (bottom : ℤ) < S.time.lo → 0 < left.count) ∧ (0 < gap → 0 < right.count) := by
  obtain ⟨T, hCount, hEvents, k, hk, hLower, hUpper⟩ := S.exists_chronology_with_eventParkingSpans hLength
  have hAround := T.exists_chronologies_around_cell k hk
  rw [hLower, hUpper] at hAround
  obtain ⟨left, right, hLeftCount, hRightCount, hLeftCells, hRightCells, hCover⟩ := hAround
  have hIndex (c : Finset (PhysicalMovieEvent ι)) (hc : c ∈ S.clusters)
      (j : ℕ) (hCell : T.cell j = S.eventParkingSpan c) : j ≠ k := by
    intro hj
    subst j
    have hLo : (S.eventParkingSpan c).lower = S.time.lo := (congrArg EventInterval.lower hCell).symm.trans hLower
    have hHi : (S.eventParkingSpan c).upper = S.time.lo + (length : ℤ) := (congrArg EventInterval.upper hCell).symm.trans hUpper
    have hOutside := S.eventParkingSpan_collectorPosition c hc
    have hPos : (0 : ℤ) < length := Int.natCast_pos.mpr hLength
    by_cases hd : S.towardCollector c = true
    · simp only [if_pos hd] at hOutside
      omega
    · simp only [if_neg hd] at hOutside
      omega
  have countPos {lo hi : ℤ} (C : LiteralMovieChronology lo hi M) (h : lo < hi) : 0 < C.count := by
    by_contra! he
    have hZero : C.count = 0 := by omega
    have ho := C.origin
    have hf := C.final
    rw [hZero] at hf
    omega
  refine ⟨T, ⟨k, hk⟩, left, right, hCount, hLower, hUpper, hLeftCount, hRightCount, by omega,
    hLeftCells, hRightCells, hEvents, ?_, ?_, (countPos left), ?_⟩
  · intro c hc hd
    obtain ⟨j, hj, hCell⟩ := hEvents c hc
    rcases hCover j hj (hIndex c hc j hCell) with ⟨q, hq, hRead⟩ | ⟨q, hq, hRead⟩
    · exact ⟨q, hq, hRead.trans hCell⟩
    · have hRight := (right.cell_bounds hq).1
      have hOutside := S.eventParkingSpan_collectorPosition c hc
      simp only [if_pos hd] at hOutside
      have hSpanPos := (S.eventParkingSpan_bounds c hc).2.1
      rw [hRead, hCell] at hRight
      have hPos : (0 : ℤ) < length := Int.natCast_pos.mpr hLength
      omega
  · intro c hc hd
    obtain ⟨j, hj, hCell⟩ := hEvents c hc
    rcases hCover j hj (hIndex c hc j hCell) with ⟨q, hq, hRead⟩ | ⟨q, hq, hRead⟩
    · have hLeft := (left.cell_bounds hq).2
      have hOutside := S.eventParkingSpan_collectorPosition c hc
      simp only [hd, Bool.false_eq_true, if_false] at hOutside
      have hSpanPos := (S.eventParkingSpan_bounds c hc).2.1
      rw [hRead, hCell] at hLeft
      have hPos : (0 : ℤ) < length := Int.natCast_pos.mpr hLength
      omega
    · exact ⟨q, hq, hRead.trans hCell⟩
  · intro hGap
    apply countPos right
    have hm := S.time.collector_right_margin
    have hp : (0 : ℤ) < gap := Int.natCast_pos.mpr hGap
    omega

end ContinuousRectangleTilings.ScheduledDirectionalMovie
