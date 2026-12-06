import Theorems.RectangleTilingsUpperCapRecodingWindow
import Theorems.RectangleTilingsActualBackwardEventChronology
import Theorems.RectangleTilingsMovieSubchronology

/-! The attached backward event consumes the first complete inward chronology cell. -/

set_option autoImplicit false
set_option maxHeartbeats 6200000
noncomputable section

namespace ContinuousRectangleTilings.UpperCapRecodingWindow

open scoped Classical

theorem attached_first_backward_timing {ι : Type} [DecidableEq ι] {P : Finset (Box 4)}
    {A : HalfOpenLatticeBox 4} {I : Finset ι} {B : ι → HalfOpenLatticeBox 4} {movie : Fin 4} {M : ℕ+}
    {kind : ι → DirectionalHoleKind movie} {bottom top length gap countBound maxWidth expansion a K : ℕ}
    {S : ScheduledDirectionalMovie P A I B movie M kind bottom top length gap countBound maxWidth expansion a K}
    (R : UpperCapRecodingWindow S) (F : S.BackwardEventChronology) (hLength : 0 < length)
    (c : Finset (PhysicalMovieEvent ι)) (hc : c ∈ S.clusters) (hDir : S.towardCollector c = false)
    (hWindow : R.window = S.recodingInterval c)
    (hLast : ∀ d ∈ S.clusters, d ≠ c → (S.band d).upper < (S.band c).lower) :
    let cKey : ↥S.backwardEvents := ⟨c, Finset.mem_filter.mpr ⟨hc, hDir⟩⟩
    let C := F.timeline
    0 < C.count ∧ F.tag 0 = some cKey ∧
    S.finalOutsideCut = (S.band c).upper ∧ C.cut 1 = -R.window.lower ∧
    R.window.upper = (S.band c).lower := by
  intro cKey C
  have hSpan := S.eventParkingSpan_readback c
  simp only [hDir, Bool.false_eq_true, if_false] at hSpan
  have hEnd : S.finalOutsideCut = (S.band c).upper := by
    have hAbove := S.eventParkingSpan_le_finalOutsideCut c hc
    rcases S.finalOutsideCut_collector_or_last_backward hLength with h | ⟨d, hd, h⟩
    · have hh := S.eventParkingSpan_collectorPosition c hc
      simp only [hDir, Bool.false_eq_true, if_false] at hh
      have hPos := (S.eventParkingSpan_bounds c hc).2.1
      omega
    · obtain ⟨hd', hDir'⟩ := Finset.mem_filter.mp hd
      by_cases hdEq : d = c
      · rw [h, hdEq, hSpan.2]
      · have hdSpan := S.eventParkingSpan_readback d
        simp only [hDir', Bool.false_eq_true, if_false] at hdSpan
        have hh := hLast d hd' hdEq
        have hCOrd := (S.band c).ordered
        omega
  have hTop : R.window.upper = (S.band c).lower := by
    rw [hWindow]
    simp only [ScheduledDirectionalMovie.recodingInterval, hDir, EventInterval.recodingWindow,
      Bool.false_eq_true, if_false]
  have hBottom : (S.eventParkingSpan c).lower = R.window.lower := by
    rw [hSpan.1, hWindow]
    simp only [ScheduledDirectionalMovie.recodingInterval, hDir, EventInterval.recodingWindow,
      Bool.false_eq_true, if_false]
  obtain ⟨k, hk, hTag⟩ := F.original_cells cKey
  have hCell := (F.tag_read k hk cKey).mp hTag
  have hKLow : C.cut k = -S.finalOutsideCut := by
    rw [← C.cell_lower hk]
    have h := congrArg EventInterval.lower hCell
    simpa only [cKey, EventInterval.reflectTime, zero_sub, ← hEnd, hSpan.2] using h
  have hFirst : k = 0 := by
    by_contra hne
    have hp := Nat.pos_of_ne_zero hne
    have h0 := C.increasing 0 (hp.trans hk)
    have h1 := C.cut_mono hp hk.le
    rw [C.origin] at h0
    change -S.finalOutsideCut < C.cut 1 at h0
    change C.cut 1 ≤ C.cut k at h1
    exact (not_lt_of_ge hKLow.le) (h0.trans_le h1)
  subst k
  have hCut : C.cut 1 = -R.window.lower := by
    rw [← C.cell_upper hk]
    have h := congrArg EventInterval.upper hCell
    simpa only [cKey, EventInterval.reflectTime, zero_sub, hBottom] using h
  exact ⟨hk, hTag, hEnd, hCut, hTop⟩

end ContinuousRectangleTilings.UpperCapRecodingWindow
