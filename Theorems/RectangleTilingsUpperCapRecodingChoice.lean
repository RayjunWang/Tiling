import Theorems.RectangleTilingsScheduledRecodingIntervals

/-! The upper cap either has its own inward recoding window or shares
the window of the unique final event that is too close to the cap. -/

set_option autoImplicit false

namespace ContinuousRectangleTilings.ScheduledDirectionalMovie

variable {ι : Type} [DecidableEq ι] {P : Finset (Box 4)} {A : HalfOpenLatticeBox 4}
  {I : Finset ι} {B : ι → HalfOpenLatticeBox 4} {movie : Fin 4} {M : ℕ+}
  {kind : ι → DirectionalHoleKind movie}
  {bottom top length gap countBound maxWidth expansion a K : ℕ}
  (S : ScheduledDirectionalMovie P A I B movie M kind bottom top length gap countBound maxWidth expansion a K)

theorem collector_recoding_margin :
    S.time.lo + (length : ℤ) + (S.recodingHeight : ℤ) ≤ A.upper movie - (top : ℤ) := by
  have h := S.time.collector_right_margin
  have hR : (S.recodingHeight : ℤ) ≤ gap := Int.ofNat_le.mpr S.recoding_fits_collector_gap
  omega

theorem upperCap_recoding_alternatives :
    let finish := A.upper movie - (top : ℤ)
    let cutoff := finish - (S.recodingHeight : ℤ)
    (∀ C ∈ S.clusters, (S.band C).upper ≤ cutoff) ∨
    ∃ C ∈ S.clusters, cutoff < (S.band C).upper ∧ S.towardCollector C = false ∧
      ∀ D ∈ S.clusters, D ≠ C → (S.band D).upper + 2 * (S.recodingHeight : ℤ) < (S.band C).lower := by
  intro finish cutoff
  have hMargin := S.collector_recoding_margin
  by_cases hClear : ∀ C ∈ S.clusters, (S.band C).upper ≤ cutoff
  · exact Or.inl hClear
  · push Not at hClear
    obtain ⟨C, hC, hNear⟩ := hClear
    have hDir : S.towardCollector C = false := by
      by_contra hd
      have he : S.towardCollector C = true := Bool.eq_true_of_not_eq_false hd
      have hRec := S.towardCollector_readback C hC
      simp only [he, if_true] at hRec
      have hu : (S.band C).upper ≤ runBandUpper A movie top (S.band C) := by
        unfold runBandUpper
        split <;> omega
      dsimp only [cutoff, finish] at hNear
      omega
    refine Or.inr ⟨C, hC, hNear, hDir, ?_⟩
    intro D hD hne
    have hD' := S.band_bounds D hD
    rcases S.distinct_event_order_with_recoding D C hD hC hne with h | h
    · exact h
    · dsimp only [cutoff, finish] at hNear
      omega

/-- If every event is far enough from the cap, the entire fixed-height
inward collar uses the same source phase and the actual last gap. -/
theorem upperCap_standalone_recoding
    (hClear : ∀ C ∈ S.clusters,
      (S.band C).upper ≤ A.upper movie - (top : ℤ) - (S.recodingHeight : ℤ)) :
    ∃ R : EventInterval,
      R.lower = A.upper movie - (top : ℤ) - (S.recodingHeight : ℤ) ∧
      R.upper = A.upper movie - (top : ℤ) ∧ R.width = S.recodingHeight ∧
      A.lower movie + (bottom : ℤ) ≤ R.lower ∧
      S.time.lo + (length : ℤ) ≤ R.lower ∧
      (∀ C ∈ S.clusters, (S.band C).upper ≤ R.lower) ∧
      R.lower ≡ A.lower movie + (bottom : ℤ) [ZMOD (M : ℤ)] ∧
      R.upper ≡ A.lower movie + (bottom : ℤ) [ZMOD (M : ℤ)] := by
  have hMargin := S.collector_recoding_margin
  let finish := A.upper movie - (top : ℤ)
  let start := A.lower movie + (bottom : ℤ)
  let R : EventInterval := ⟨finish - (S.recodingHeight : ℤ), finish, by omega⟩
  have hWidth : R.width = S.recodingHeight := by
    apply Int.ofNat_inj.mp
    rw [R.width_cast]
    change finish - (finish - (S.recodingHeight : ℤ)) = _
    omega
  let T := S.time.chronology
  have hEnd := T.phase T.count le_rfl
  rw [T.final] at hEnd
  have hPer : (M : ℤ) ∣ (S.recodingHeight : ℤ) := by exact_mod_cast S.recoding_periodic
  have hBeg : R.lower ≡ start [ZMOD (M : ℤ)] := by
    change finish - (S.recodingHeight : ℤ) ≡ start [ZMOD (M : ℤ)]
    simpa only [sub_zero] using hEnd.sub (Int.modEq_zero_iff_dvd.mpr hPer)
  have hTime := S.time.within.1
  refine ⟨R, rfl, rfl, hWidth, ?_, ?_, hClear, hBeg, hEnd⟩
  · change start ≤ finish - (S.recodingHeight : ℤ)
    dsimp only [start, finish]
    omega
  · change S.time.lo + (length : ℤ) ≤ finish - (S.recodingHeight : ℤ)
    dsimp only [finish]
    omega

end ContinuousRectangleTilings.ScheduledDirectionalMovie
