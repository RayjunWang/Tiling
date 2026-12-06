import Theorems.RectangleTilingsActualBottomBootstrap

/-! The bootstrap ends at the first actual forward event, with its
complete parking span still untouched, or directly at the collector
when no event occurs on that side.
-/

set_option autoImplicit false
set_option maxHeartbeats 4500000
noncomputable section

namespace ContinuousRectangleTilings.ScheduledDirectionalMovie

open scoped Classical

variable {ι : Type} [DecidableEq ι] {P : Finset (Box 4)} {A : HalfOpenLatticeBox 4}
  {I : Finset ι} {B : ι → HalfOpenLatticeBox 4} {movie : Fin 4} {M : ℕ+}
  {kind : ι → DirectionalHoleKind movie} {bottom top length gap countBound maxWidth expansion a K : ℕ}
  (S : ScheduledDirectionalMovie P A I B movie M kind bottom top length gap countBound maxWidth expansion a K)

theorem initialBootstrap_end : A.lower movie + ((bottom + S.initialOutsideWidth : ℕ) : ℤ) = S.initialOutsideCut := by
  rw [Nat.cast_add, S.initialOutsideWidth_cast]
  ring

theorem initialOutsideCut_collector_or_first_forward (hLength : 0 < length) :
    S.initialOutsideCut = S.time.lo ∨
      ∃ c ∈ S.clusters, S.towardCollector c = true ∧
        S.initialOutsideCut = (S.band c).lower ∧
        S.initialOutsideCut = (S.eventParkingSpan c).lower ∧
        ∀ d ∈ S.clusters, S.initialOutsideCut ≤ (S.eventParkingSpan d).lower := by
  by_cases hCollector : S.initialOutsideCut = S.time.lo
  · exact Or.inl hCollector
  have hm := Finset.min'_mem (insert S.time.lo (S.clusters.image fun c => (S.band c).lower)) (by simp)
  change S.initialOutsideCut ∈ insert S.time.lo (S.clusters.image fun c => (S.band c).lower) at hm
  rcases Finset.mem_insert.mp hm with he | hm
  · exact (hCollector he).elim
  obtain ⟨c, hc, he⟩ := Finset.mem_image.mp hm
  have direction (d : Finset (PhysicalMovieEvent ι)) (hd : d ∈ S.clusters)
      (hCut : S.initialOutsideCut = (S.band d).lower) : S.towardCollector d = true := by
    cases hs : S.towardCollector d
    · have hPosition := S.eventParkingSpan_collectorPosition d hd
      simp only [hs, Bool.false_eq_true, if_false] at hPosition
      have hLower : (S.eventParkingSpan d).lower ≤ (S.band d).lower := min_le_left _ _
      have hFirst := S.initialOutsideCut_le_collector
      have hPos := Int.natCast_pos.mpr hLength
      omega
    · rfl
  have hDir := direction c hc he.symm
  have hRead := S.eventParkingSpan_readback c
  simp only [if_pos hDir] at hRead
  refine Or.inr ⟨c, hc, hDir, he.symm, he.symm.trans hRead.1.symm, ?_⟩
  intro d hd
  cases hs : S.towardCollector d
  · have hPosition := S.eventParkingSpan_collectorPosition d hd
    simp only [hs, Bool.false_eq_true, if_false] at hPosition
    have hFirst := S.initialOutsideCut_le_collector
    have hNonneg := Int.natCast_nonneg length
    omega
  · have h := S.eventParkingSpan_readback d
    simp only [if_pos hs] at h
    rw [h.1]
    exact S.initialOutsideCut_le_band d hd

theorem initialOutsideCut_eq_collector_iff_no_forward (hLength : 0 < length) :
    S.initialOutsideCut = S.time.lo ↔ ∀ c ∈ S.clusters, S.towardCollector c ≠ true := by
  constructor
  · intro he c hc hDir
    have hFirst := S.initialOutsideCut_le_band c hc
    rw [he] at hFirst
    have hPosition := S.eventParkingSpan_collectorPosition c hc
    simp only [if_pos hDir] at hPosition
    have hRead := S.eventParkingSpan_readback c
    simp only [if_pos hDir] at hRead
    have hPos := (S.eventParkingSpan_bounds c hc).2.1
    omega
  · intro h
    rcases S.initialOutsideCut_collector_or_first_forward hLength with he | ⟨c, hc, hd, _⟩
    · exact he
    · exact (h c hc hd).elim

end ContinuousRectangleTilings.ScheduledDirectionalMovie
