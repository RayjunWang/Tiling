import Theorems.RectangleTilingsUpperCapRecodingWindow

/-! The corresponding bottom choice. A standalone collar is event-free;
its placement before the collector needs explicit left slack, which the
current scheduler does not store. The shared-first-core case has that
ordering automatically. -/

set_option autoImplicit false
set_option maxHeartbeats 2100000
noncomputable section

namespace ContinuousRectangleTilings

open scoped Classical

structure BottomCapRecodingWindow {ι : Type} [DecidableEq ι] {P : Finset (Box 4)} {A : HalfOpenLatticeBox 4}
    {I : Finset ι} {B : ι → HalfOpenLatticeBox 4} {movie : Fin 4} {M : ℕ+}
    {kind : ι → DirectionalHoleKind movie}
    {bottom top length gap countBound maxWidth expansion a K : ℕ}
    (S : ScheduledDirectionalMovie P A I B movie M kind bottom top length gap countBound maxWidth expansion a K) where
  window : EventInterval
  width : window.width = S.recodingHeight
  inside : A.lower movie + (bottom : ℤ) ≤ window.lower ∧ window.upper ≤ A.upper movie - (top : ℤ)
  phase : A.lower movie + (bottom : ℤ) ≡ window.lower [ZMOD (M : ℤ)]
  location :
    (window.lower = A.lower movie + (bottom : ℤ) ∧
      window.upper = A.lower movie + (bottom : ℤ) + (S.recodingHeight : ℤ) ∧
      ∀ D ∈ S.clusters, window.upper ≤ (S.band D).lower) ∨
      ∃ C ∈ S.clusters, (S.band C).lower < A.lower movie + (bottom : ℤ) + (S.recodingHeight : ℤ) ∧
        S.towardCollector C = true ∧ window = S.recodingInterval C ∧
        ∀ D ∈ S.clusters, D ≠ C → (S.band C).upper + 2 * (S.recodingHeight : ℤ) < (S.band D).lower

namespace ScheduledDirectionalMovie

variable {ι : Type} [DecidableEq ι] {P : Finset (Box 4)} {A : HalfOpenLatticeBox 4}
    {I : Finset ι} {B : ι → HalfOpenLatticeBox 4} {movie : Fin 4} {M : ℕ+}
    {kind : ι → DirectionalHoleKind movie}
    {bottom top length gap countBound maxWidth expansion a K : ℕ}
    (S : ScheduledDirectionalMovie P A I B movie M kind bottom top length gap countBound maxWidth expansion a K)

theorem exists_bottomCapRecodingWindow : Nonempty (BottomCapRecodingWindow S) := by
  let start := A.lower movie + (bottom : ℤ)
  have hLength : 0 < length := by
    have h := S.time.chronology.cell_positive S.time.collector.isLt
    rw [S.time.collector_lower, S.time.collector_upper] at h
    omega
  by_cases hClear : ∀ C ∈ S.clusters, start + (S.recodingHeight : ℤ) ≤ (S.band C).lower
  · let W : EventInterval := ⟨start, start + (S.recodingHeight : ℤ), by omega⟩
    have hW : W.width = S.recodingHeight := by
      apply Int.ofNat_inj.mp
      rw [W.width_cast]
      change start + (S.recodingHeight : ℤ) - start = _
      ring
    have hRoom := S.collector_recoding_margin
    have hStart := S.time.within.1
    exact ⟨⟨W, hW, ⟨le_rfl, by dsimp only [W, start]; omega⟩, Int.ModEq.refl _,
      Or.inl ⟨rfl, rfl, hClear⟩⟩⟩
  · push Not at hClear
    obtain ⟨C, hC, hNear⟩ := hClear
    have hDir : S.towardCollector C = true := by
      cases hd : S.towardCollector C
      · have hRec := S.towardCollector_readback C hC
        simp only [hd, Bool.false_eq_true, if_false] at hRec
        have hLow : runBandLower A movie bottom (S.band C) ≤ (S.band C).lower := by
          unfold runBandLower
          split <;> omega
        have hGap : (S.recodingHeight : ℤ) ≤ gap := Int.ofNat_le.mpr S.recoding_fits_collector_gap
        have hStart := S.time.within.1
        dsimp only [start] at hNear
        omega
      · rfl
    have hFirst : ∀ D ∈ S.clusters, D ≠ C →
        (S.band C).upper + 2 * (S.recodingHeight : ℤ) < (S.band D).lower := by
      intro D hD hne
      rcases S.distinct_event_order_with_recoding C D hC hD hne.symm with h | h
      · exact h
      · have hD' := S.band_bounds D hD
        dsimp only [start] at hNear
        omega
    exact ⟨⟨S.recodingInterval C, S.recodingInterval_width C, S.recodingInterval_inside C hC,
      (S.recodingInterval_phases C hC).1.symm, Or.inr ⟨C, hC, hNear, hDir, rfl, hFirst⟩⟩⟩

end ScheduledDirectionalMovie

namespace BottomCapRecodingWindow

variable {ι : Type} [DecidableEq ι] {P : Finset (Box 4)} {A : HalfOpenLatticeBox 4}
    {I : Finset ι} {B : ι → HalfOpenLatticeBox 4} {movie : Fin 4} {M : ℕ+}
    {kind : ι → DirectionalHoleKind movie}
    {bottom top length gap countBound maxWidth expansion a K : ℕ}
    {S : ScheduledDirectionalMovie P A I B movie M kind bottom top length gap countBound maxWidth expansion a K}

def crossing (R : BottomCapRecodingWindow S) : EventInterval :=
  ⟨A.lower movie + (bottom : ℤ), R.window.lower, R.inside.1⟩

theorem window_clear (R : BottomCapRecodingWindow S) :
    ∀ D ∈ S.clusters, (S.band D).upper ≤ R.window.lower ∨ R.window.upper ≤ (S.band D).lower := by
  rcases R.location with ⟨_, _, hClear⟩ | ⟨C, hC, _, _, hWindow, _⟩
  · exact fun D hD => Or.inr (hClear D hD)
  · rw [hWindow]
    exact S.recodingInterval_clear C hC

theorem before_collector_of_left_margin (R : BottomCapRecodingWindow S)
    (hLeft : A.lower movie + (bottom : ℤ) + (S.recodingHeight : ℤ) ≤ S.time.lo) :
    R.window.upper ≤ S.time.lo := by
  rcases R.location with ⟨_, hUpper, _⟩ | ⟨C, hC, _, hDir, hWindow, _⟩
  · exact hUpper.trans_le hLeft
  · have hRec := S.towardCollector_readback C hC
    simp only [hDir, if_true] at hRec
    have hUp : (S.band C).upper ≤ runBandUpper A movie top (S.band C) := by
      unfold runBandUpper
      split <;> omega
    have hGap : (S.recodingHeight : ℤ) ≤ gap := Int.ofNat_le.mpr S.recoding_fits_collector_gap
    rw [hWindow]
    simp only [ScheduledDirectionalMovie.recodingInterval, hDir, EventInterval.recodingWindow, if_true]
    omega

end BottomCapRecodingWindow
end ContinuousRectangleTilings
