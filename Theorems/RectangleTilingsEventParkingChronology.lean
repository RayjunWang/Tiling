import Theorems.RectangleTilingsCapRecodingChronology
import Theorems.RectangleTilingsOnlineParkedChainReadback

/-! The original event and its complete adjacent parking collar
form one indivisible chronological cell. The collector keeps its
literal original faces. -/

set_option autoImplicit false
set_option maxHeartbeats 5200000
noncomputable section

namespace ContinuousRectangleTilings.ScheduledDirectionalMovie

open scoped Classical

variable {ι : Type} [DecidableEq ι] {P : Finset (Box 4)} {A : HalfOpenLatticeBox 4}
  {I : Finset ι} {B : ι → HalfOpenLatticeBox 4} {movie : Fin 4} {M : ℕ+}
  {kind : ι → DirectionalHoleKind movie} {bottom top length gap countBound maxWidth expansion a K : ℕ}
  (S : ScheduledDirectionalMovie P A I B movie M kind bottom top length gap countBound maxWidth expansion a K)

def eventParkingSpan (c : Finset (PhysicalMovieEvent ι)) : EventInterval :=
  ⟨min (S.band c).lower (S.recodingInterval c).lower,
    max (S.band c).upper (S.recodingInterval c).upper,
    (min_le_left _ _).trans ((S.band c).ordered.trans (le_max_left _ _))⟩

theorem eventParkingSpan_readback (c : Finset (PhysicalMovieEvent ι)) :
    let H := S.recodingHeight
    let V := S.eventParkingSpan c
    let W := S.band c
    if S.towardCollector c then
      V.lower = W.lower ∧ V.upper = W.upper + (H : ℤ)
    else V.lower = W.lower - (H : ℤ) ∧ V.upper = W.upper := by
  intro H V W
  have h := (S.band c).ordered
  have hH := Int.natCast_nonneg S.recodingHeight
  by_cases hd : S.towardCollector c = true
  · simp only [if_pos hd, V, W, H, eventParkingSpan, recodingInterval, EventInterval.recodingWindow]
    exact ⟨min_eq_left h, max_eq_right (by omega)⟩
  · simp only [if_neg hd, V, W, H, eventParkingSpan, recodingInterval, EventInterval.recodingWindow]
    exact ⟨min_eq_right (by omega), max_eq_left h⟩

theorem eventParkingSpan_bounds (c : Finset (PhysicalMovieEvent ι)) (hc : c ∈ S.clusters) :
    A.lower movie + (bottom : ℤ) ≤ (S.eventParkingSpan c).lower ∧
    (S.eventParkingSpan c).lower < (S.eventParkingSpan c).upper ∧
    (S.eventParkingSpan c).upper ≤ A.upper movie - (top : ℤ) ∧
    (S.eventParkingSpan c).width = (S.band c).width + S.recodingHeight := by
  have hEvent := S.band_bounds c hc
  have hPark := S.recodingInterval_inside c hc
  let V := S.eventParkingSpan c
  have hl : V.lower ≤ (S.band c).lower := min_le_left _ _
  have hu : (S.band c).upper ≤ V.upper := le_max_left _ _
  refine ⟨le_min hEvent.1 hPark.1, hl.trans_lt (hEvent.2.1.trans_le hu),
    max_le hEvent.2.2.1 hPark.2, ?_⟩
  apply Int.ofNat_inj.mp
  rw [Nat.cast_add, EventInterval.width_cast, EventInterval.width_cast]
  have hRead := S.eventParkingSpan_readback c
  by_cases hd : S.towardCollector c = true
  · simp only [if_pos hd] at hRead
    rw [hRead.1, hRead.2]
    ring
  · simp only [if_neg hd] at hRead
    rw [hRead.1, hRead.2]
    ring

theorem eventParkingSpan_phases (c : Finset (PhysicalMovieEvent ι)) (hc : c ∈ S.clusters) :
    (S.eventParkingSpan c).lower ≡ A.lower movie + (bottom : ℤ) [ZMOD (M : ℤ)] ∧
    (S.eventParkingSpan c).upper ≡ A.lower movie + (bottom : ℤ) [ZMOD (M : ℤ)] := by
  obtain ⟨hL, hU⟩ := S.event_phases c hc
  obtain ⟨hPL, hPU⟩ := S.recodingInterval_phases c hc
  have h := S.eventParkingSpan_readback c
  by_cases hd : S.towardCollector c = true
  · simp only [if_pos hd] at h
    refine ⟨h.1.symm ▸ hL, ?_⟩
    simp only [recodingInterval, EventInterval.recodingWindow, if_pos hd] at hPU
    exact h.2.symm ▸ hPU
  · simp only [if_neg hd] at h
    refine ⟨?_, h.2.symm ▸ hU⟩
    simp only [recodingInterval, EventInterval.recodingWindow, if_neg hd] at hPL
    exact h.1.symm ▸ hPL

theorem eventParkingSpan_order (c d : Finset (PhysicalMovieEvent ι)) (hc : c ∈ S.clusters)
    (hd : d ∈ S.clusters) (hne : c ≠ d) :
    (S.eventParkingSpan c).Separated (S.eventParkingSpan d) := by
  have hH := Int.natCast_nonneg S.recodingHeight
  have limits (p : Finset (PhysicalMovieEvent ι)) :
      (S.band p).lower - (S.recodingHeight : ℤ) ≤ (S.eventParkingSpan p).lower ∧
      (S.eventParkingSpan p).upper ≤ (S.band p).upper + (S.recodingHeight : ℤ) := by
    have h := S.eventParkingSpan_readback p
    by_cases hp : S.towardCollector p = true
    · simp only [if_pos hp] at h
      omega
    · simp only [if_neg hp] at h
      omega
  have hC := limits c
  have hD := limits d
  rcases S.distinct_event_order_with_recoding c d hc hd hne with h | h
  · exact Or.inl (by omega)
  · exact Or.inr (by omega)

theorem eventParkingSpan_collectorPosition (c : Finset (PhysicalMovieEvent ι)) (hc : c ∈ S.clusters) :
    if S.towardCollector c then (S.eventParkingSpan c).upper ≤ S.time.lo
    else S.time.lo + (length : ℤ) ≤ (S.eventParkingSpan c).lower := by
  have h := S.towardCollector_readback c hc
  have hV := S.eventParkingSpan_readback c
  have hGap : (S.recodingHeight : ℤ) ≤ gap := Int.ofNat_le.mpr S.recoding_fits_collector_gap
  have hLo : runBandLower A movie bottom (S.band c) ≤ (S.band c).lower := by
    unfold runBandLower
    split <;> omega
  have hHi : (S.band c).upper ≤ runBandUpper A movie top (S.band c) := by
    unfold runBandUpper
    split <;> omega
  by_cases hd : S.towardCollector c = true
  · simp only [if_pos hd] at hV h ⊢
    omega
  · simp only [if_neg hd] at hV h ⊢
    omega

theorem exists_chronology_with_eventParkingSpans (hLength : 0 < length) :
    let start := A.lower movie + (bottom : ℤ)
    let finish := A.upper movie - (top : ℤ)
    ∃ T : LiteralMovieChronology start finish M,
      T.count ≤ 6 * countBound + 3 ∧
      (∀ c ∈ S.clusters, ∃ k < T.count, T.cell k = S.eventParkingSpan c) ∧
      ∃ k < T.count, (T.cell k).lower = S.time.lo ∧ (T.cell k).upper = S.time.lo + (length : ℤ) := by
  intro start finish
  let U := insert none (S.clusters.image some)
  let core : EventInterval := ⟨S.time.lo, S.time.lo + (length : ℤ), by omega⟩
  let band : Option (Finset (PhysicalMovieEvent ι)) → EventInterval := fun p => p.elim core S.eventParkingSpan
  have some_mem (c : Finset (PhysicalMovieEvent ι)) : some c ∈ U ↔ c ∈ S.clusters := by simp [U]
  have cover (p : Option (Finset (PhysicalMovieEvent ι))) (hp : p ∈ U) :
      start ≤ (band p).lower ∧ (band p).lower < (band p).upper ∧ (band p).upper ≤ finish := by
    cases p with
    | none =>
      have h := S.time.within
      exact ⟨h.1, by change S.time.lo < S.time.lo + (length : ℤ); omega, h.2⟩
    | some c =>
      have h := S.eventParkingSpan_bounds c ((some_mem c).mp hp)
      exact ⟨h.1, h.2.1, h.2.2.1⟩
  have phases (p : Option (Finset (PhysicalMovieEvent ι))) (hp : p ∈ U) :
      (band p).lower ≡ start [ZMOD (M : ℤ)] ∧ (band p).upper ≡ start [ZMOD (M : ℤ)] := by
    cases p with
    | none => exact ⟨S.time.lower_phase, S.time.upper_phase⟩
    | some c => exact S.eventParkingSpan_phases c ((some_mem c).mp hp)
  have outside (c : Finset (PhysicalMovieEvent ι)) (hc : c ∈ S.clusters) :
      (S.eventParkingSpan c).upper ≤ core.lower ∨ core.upper ≤ (S.eventParkingSpan c).lower := by
    have h := S.eventParkingSpan_collectorPosition c hc
    by_cases he : S.towardCollector c = true
    · exact Or.inl (by simpa only [if_pos he] using h)
    · exact Or.inr (by simpa only [if_neg he] using h)
  have pair : (U : Set _).Pairwise fun p q =>
      (band p).upper ≤ (band q).lower ∨ (band q).upper ≤ (band p).lower := by
    intro p hp q hq hne
    cases p with
    | none =>
      cases q with
      | none => exact (hne rfl).elim
      | some d => exact (outside d ((some_mem d).mp hq)).symm
    | some c =>
      cases q with
      | none => exact outside c ((some_mem c).mp hp)
      | some d =>
        rcases S.eventParkingSpan_order c d ((some_mem c).mp hp) ((some_mem d).mp hq)
            (fun h => hne (congrArg some h)) with h | h
        · exact Or.inl h.le
        · exact Or.inr h.le
  have hInitial : start ≤ finish := by
    have h := S.time.within
    dsimp only [start, finish]
    omega
  let old := S.time.chronology
  have hFinish : finish ≡ start [ZMOD (M : ℤ)] := by
    have h := old.phase old.count le_rfl
    rw [old.final] at h
    exact h
  obtain ⟨T, hCount, read⟩ := exists_literalMovieChronology_of_nonoverlapping_bands U band start finish M
    hInitial hFinish cover phases pair
  have hCards : U.card ≤ S.clusters.card + 1 :=
    (Finset.card_insert_le _ _).trans (Nat.add_le_add_right Finset.card_image_le _)
  have hN := S.count
  refine ⟨T, by omega, fun c hc => read (some c) ((some_mem c).mpr hc), ?_⟩
  obtain ⟨k, hk, he⟩ := read none (Finset.mem_insert_self _ _)
  exact ⟨k, hk, congrArg EventInterval.lower he, congrArg EventInterval.upper he⟩

end ContinuousRectangleTilings.ScheduledDirectionalMovie
