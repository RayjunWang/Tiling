import Theorems.RectangleTilingsScheduledRecodingIntervals

/-! Retain both real event bands and their adjacent periodic recoding
windows in the same literal chronology. -/

set_option autoImplicit false
set_option maxHeartbeats 4300000

namespace ContinuousRectangleTilings.ScheduledDirectionalMovie

variable {ι : Type} [DecidableEq ι] {P : Finset (Box 4)} {A : HalfOpenLatticeBox 4}
  {I : Finset ι} {B : ι → HalfOpenLatticeBox 4} {movie : Fin 4} {M : ℕ+}
  {kind : ι → DirectionalHoleKind movie}
  {bottom top length gap countBound maxWidth expansion a K : ℕ}
  (S : ScheduledDirectionalMovie P A I B movie M kind bottom top length gap countBound maxWidth expansion a K)

theorem exists_chronology_with_recoding (hCollect : 0 < length) (hRecode : 0 < S.recodingHeight) :
    let start := A.lower movie + (bottom : ℤ)
    let finish := A.upper movie - (top : ℤ)
    ∃ T : LiteralMovieChronology start finish M,
      T.count ≤ 12 * countBound + 3 ∧
      (∀ c ∈ S.clusters, ∃ k < T.count, T.cell k = S.band c) ∧
      (∀ c ∈ S.clusters, ∃ k < T.count, T.cell k = S.recodingInterval c) ∧
      ∃ k < T.count, (T.cell k).lower = S.time.lo ∧ (T.cell k).upper = S.time.lo + (length : ℤ) := by
  classical
  intro start finish
  let T₀ := S.time.chronology
  let pool := S.clusters.disjSum S.clusters
  let tags := insert none (pool.image some)
  let collector : EventInterval := ⟨S.time.lo, S.time.lo + (length : ℤ), by omega⟩
  let interval (p : Option (Finset (PhysicalMovieEvent ι) ⊕ Finset (PhysicalMovieEvent ι))) :=
    p.elim collector (Sum.elim S.band S.recodingInterval)
  have hSome (p : Finset (PhysicalMovieEvent ι) ⊕ Finset (PhysicalMovieEvent ι)) :
      some p ∈ tags ↔ p ∈ pool := by simp [tags]
  have hNone : (none : Option (Finset (PhysicalMovieEvent ι) ⊕ Finset (PhysicalMovieEvent ι))) ∈ tags :=
    Finset.mem_insert_self _ _
  have hInitial : start ≤ finish := by
    have h := S.time.within
    omega
  have hFinal : finish ≡ start [ZMOD (M : ℤ)] := by
    have hx := T₀.phase T₀.count le_rfl
    rw [T₀.final] at hx
    exact hx
  have hRecodingPositive (c : Finset (PhysicalMovieEvent ι)) :
      (S.recodingInterval c).lower < (S.recodingInterval c).upper := by
    have h := (S.recodingInterval c).width_cast
    rw [S.recodingInterval_width c] at h
    have hp : (0 : ℤ) < S.recodingHeight := by exact_mod_cast hRecode
    omega
  have hBoxes (p : Option (Finset (PhysicalMovieEvent ι) ⊕ Finset (PhysicalMovieEvent ι))) (hp : p ∈ tags) :
      start ≤ (interval p).lower ∧ (interval p).lower < (interval p).upper ∧ (interval p).upper ≤ finish := by
    cases p with
    | none => exact ⟨S.time.within.1, by change S.time.lo < S.time.lo + (length : ℤ); omega, S.time.within.2⟩
    | some p =>
      have hp := (hSome p).mp hp
      cases p with
      | inl c =>
          have hc := S.band_bounds c (Finset.inl_mem_disjSum.mp hp)
          exact ⟨hc.1, hc.2.1, hc.2.2.1⟩
      | inr c =>
          have hc := S.recodingInterval_inside c (Finset.inr_mem_disjSum.mp hp)
          exact ⟨hc.1, hRecodingPositive c, hc.2⟩
  have hPhases (p : Option (Finset (PhysicalMovieEvent ι) ⊕ Finset (PhysicalMovieEvent ι))) (hp : p ∈ tags) :
      (interval p).lower ≡ start [ZMOD (M : ℤ)] ∧ (interval p).upper ≡ start [ZMOD (M : ℤ)] := by
    cases p with
    | none => exact ⟨S.time.lower_phase, S.time.upper_phase⟩
    | some p =>
      have hp := (hSome p).mp hp
      cases p with
      | inl c => exact S.event_phases c (Finset.inl_mem_disjSum.mp hp)
      | inr c => exact S.recodingInterval_phases c (Finset.inr_mem_disjSum.mp hp)
  have hCoreCollector (c : Finset (PhysicalMovieEvent ι)) (hc : c ∈ S.clusters) :
      (S.band c).upper ≤ collector.lower ∨ collector.upper ≤ (S.band c).lower := by
    have hl : runBandLower A movie bottom (S.band c) ≤ (S.band c).lower := by
      unfold runBandLower
      split <;> omega
    have hu : (S.band c).upper ≤ runBandUpper A movie top (S.band c) := by
      unfold runBandUpper
      split <;> omega
    obtain h | h := S.time.run_clear c hc
    · exact Or.inr (by change S.time.lo + (length : ℤ) ≤ (S.band c).lower; omega)
    · exact Or.inl (by change (S.band c).upper ≤ S.time.lo; omega)
  have hCollectorApart (p : Finset (PhysicalMovieEvent ι) ⊕ Finset (PhysicalMovieEvent ι)) (hp : p ∈ pool) :
      (interval (some p)).upper ≤ collector.lower ∨ collector.upper ≤ (interval (some p)).lower := by
    cases p with
    | inl c => exact hCoreCollector c (Finset.inl_mem_disjSum.mp hp)
    | inr c => exact S.recodingInterval_avoids_collector c (Finset.inr_mem_disjSum.mp hp)
  have hPair : (tags : Set _).Pairwise fun p q =>
      (interval p).upper ≤ (interval q).lower ∨ (interval q).upper ≤ (interval p).lower := by
    intro p hp q hq hne
    cases p with
    | none =>
      cases q with
      | none => exact (hne rfl).elim
      | some q => exact (hCollectorApart q ((hSome q).mp hq)).symm
    | some p =>
      have hp := (hSome p).mp hp
      cases q with
      | none => exact hCollectorApart p hp
      | some q =>
        have hq := (hSome q).mp hq
        cases p with
        | inl c =>
          have hc := Finset.inl_mem_disjSum.mp hp
          cases q with
          | inl d =>
              have hd := Finset.inl_mem_disjSum.mp hq
              have hn : c ≠ d := fun e => hne (congrArg (some ∘ Sum.inl) e)
              rcases S.distinct_event_order_with_recoding c d hc hd hn with h | h
              · exact Or.inl (by change (S.band c).upper ≤ (S.band d).lower; omega)
              · exact Or.inr (by change (S.band d).upper ≤ (S.band c).lower; omega)
          | inr d => exact S.recodingInterval_clear d (Finset.inr_mem_disjSum.mp hq) c hc
        | inr c =>
          have hc := Finset.inr_mem_disjSum.mp hp
          cases q with
          | inl d => exact (S.recodingInterval_clear c hc d (Finset.inl_mem_disjSum.mp hq)).symm
          | inr d =>
              have hd := Finset.inr_mem_disjSum.mp hq
              have hn : c ≠ d := fun e => hne (congrArg (some ∘ Sum.inr) e)
              rcases S.recodingIntervals_separated c d hc hd hn with h | h
              · exact Or.inl h.le
              · exact Or.inr h.le
  obtain ⟨T, hCount, read⟩ := exists_literalMovieChronology_of_nonoverlapping_bands tags interval start finish M
    hInitial hFinal hBoxes hPhases hPair
  have hCard : tags.card ≤ 2 * S.clusters.card + 1 := by
    have hA := Finset.card_insert_le (none : Option (Finset (PhysicalMovieEvent ι) ⊕ Finset (PhysicalMovieEvent ι)))
      (pool.image some)
    have hB : (pool.image some).card ≤ pool.card := Finset.card_image_le
    have hC := Finset.card_disjSum S.clusters S.clusters
    change pool.card = S.clusters.card + S.clusters.card at hC
    change tags.card ≤ (pool.image some).card + 1 at hA
    omega
  refine ⟨T, by have h := S.count; omega, ?_, ?_, ?_⟩
  · intro c hc
    exact read (some (.inl c)) ((hSome _).mpr (Finset.inl_mem_disjSum.mpr hc))
  · intro c hc
    exact read (some (.inr c)) ((hSome _).mpr (Finset.inr_mem_disjSum.mpr hc))
  · obtain ⟨k, hk, he⟩ := read none hNone
    exact ⟨k, hk, congrArg EventInterval.lower he, congrArg EventInterval.upper he⟩

end ContinuousRectangleTilings.ScheduledDirectionalMovie
