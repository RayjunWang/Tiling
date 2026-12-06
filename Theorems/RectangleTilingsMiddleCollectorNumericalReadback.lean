import Theorems.RectangleTilingsUniformMiddleCollectorNumerics
import Theorems.RectangleTilingsActualCollectorTerminalTimes

/-! Read actual collector windows, chronology cells, source periods and
finite source counts into the uniform numerical middle budget. -/

set_option autoImplicit false
set_option maxHeartbeats 4000000
noncomputable section
namespace ContinuousRectangleTilings
open StraightMovieBridge

variable {P : Finset (Box 4)} {M : ℕ+} {movie : Fin 4}
  {cutoff oldBound pad physicalBound rawBound physicalCount sourceCount spineMinimum capMinimum : ℕ}
  {cellSize meshSize oldClear : Fin 3 → ℕ}

theorem MiddleCollectorNumerics.exists_actualWindow
    (N : MiddleCollectorNumerics P M movie cutoff oldBound pad physicalBound rawBound physicalCount
      sourceCount spineMinimum capMinimum cellSize meshSize oldClear)
    (A : HalfOpenLatticeBox 3) (r : CollectorPhaseGroup M)
    (hAmbient : ∀ j, (N.ambientMinimum : ℤ) ≤ A.upper j - A.lower j) :
    ∃ window : SelectedLiteralPhaseWindow A r pad,
      N.normalSize ≤ window.finish - window.start ∧
      2 * (((M : ℕ) * (cutoff + 1) : ℕ) : ℤ) ≤ window.finish - window.start := by
  obtain ⟨window⟩ := SelectedLiteralPhaseWindow.exists_of_room A r pad (N.cap_room.trans_le (hAmbient r.1))
  exact ⟨window, window.length_ge_of_ambient _ (N.normal_room.trans (hAmbient r.1)),
    window.length_ge_of_ambient _ (N.entering_room.trans (hAmbient r.1))⟩

theorem MiddleCollectorNumerics.actual_geometry_thresholds
    (N : MiddleCollectorNumerics P M movie cutoff oldBound pad physicalBound rawBound physicalCount
      sourceCount spineMinimum capMinimum cellSize meshSize oldClear)
    (A : HalfOpenLatticeBox 3) (r : CollectorPhaseGroup M) (height : ℕ)
    (hAmbient : ∀ j, (N.ambientMinimum : ℤ) ≤ A.upper j - A.lower j)
    (hMovie : N.movieMinimum ≤ height) :
    ((2 * meshSize r.1 + 6 * cellSize r.1 + 1 : ℕ) : ℤ) ≤ height ∧
    (∀ j ≠ r.1, ((5 * meshSize r.1 + 8 * cellSize r.1 : ℕ) : ℤ) ≤ A.upper j - A.lower j) ∧
    (∀ j ≠ r.1, (N.fine : ℤ) ≤ A.upper j - A.lower j) ∧
    (∀ j ≠ r.1, N.width ≤ A.upper j - A.lower j) ∧
    (∀ j, A.lower j ≤ A.upper j) := by
  refine ⟨Int.ofNat_le.mpr ((N.movie_height r.1).trans hMovie), ?_, ?_, ?_, ?_⟩
  · intro j _
    exact (Int.ofNat_le.mpr (N.lateral r.1)).trans (hAmbient j)
  · intro j _
    exact (Int.ofNat_le.mpr N.fine_room).trans (hAmbient j)
  · intro j _
    exact N.transverse_room.trans (hAmbient j)
  · intro j
    have h := hAmbient j
    have hp := Int.natCast_nonneg N.ambientMinimum
    omega

theorem MiddleCollectorNumerics.chronology_phase_height
    (N : MiddleCollectorNumerics P M movie cutoff oldBound pad physicalBound rawBound physicalCount
      sourceCount spineMinimum capMinimum cellSize meshSize oldClear)
    {start finish : ℤ} (C : LiteralMovieChronology start finish M) (hCount : C.count = 3 * (M : ℕ))
    (hHeight : ∀ k < C.count, N.movieMinimum ≤ (C.cell k).width) (r : CollectorPhaseGroup M) :
    ((2 * meshSize r.1 + 6 * cellSize r.1 + 1 : ℕ) : ℤ) ≤
      (C.cell (collectorPhaseIndex M r).val).width ∧
    (M : ℕ) ∣ (C.cell (collectorPhaseIndex M r).val).width := by
  have hk : (collectorPhaseIndex M r).val < C.count := hCount.symm ▸ (collectorPhaseIndex M r).isLt
  exact ⟨Int.ofNat_le.mpr ((N.movie_height r.1).trans (hHeight _ hk)), C.cell_width_dvd hk⟩

theorem PeriodicMovieClip.normal_width_ge_period (X : PeriodicMovieClip M movie)
    (hPositive : X.footprint.lower X.normal < X.footprint.upper X.normal) :
    (M : ℤ) ≤ X.footprint.upper X.normal - X.footprint.lower X.normal := by
  have hLen := X.normalLength_cast
  have hPos : 0 < X.normalLength := by
    change (X.normalLength : ℤ) = X.footprint.upper X.normal - X.footprint.lower X.normal at hLen
    omega
  have h := Int.ofNat_le.mpr (Nat.le_of_dvd hPos X.normalLength_dvd)
  simpa only [X.normalLength_cast, PeriodicMovieClip.normalStart] using h

theorem PeriodicMovieClip.normal_width_ge_early_cutoff (X : PeriodicMovieClip M movie)
    (hCutoff : cutoff ≤ (M : ℕ))
    (hPositive : X.footprint.lower X.normal < X.footprint.upper X.normal) :
    (cutoff : ℤ) ≤ X.footprint.upper X.normal - X.footprint.lower X.normal :=
  (Int.ofNat_le.mpr hCutoff).trans (X.normal_width_ge_period hPositive)

theorem MiddleCollectorNumerics.actual_source_counts
    (N : MiddleCollectorNumerics P M movie cutoff oldBound pad physicalBound rawBound physicalCount
      sourceCount spineMinimum capMinimum cellSize meshSize oldClear)
    {ι κ υ : Type} [Fintype υ] (J : Finset ι) (K : Finset κ)
    (hPhysical : Fintype.card υ ≤ physicalCount) (hSources : J.card + K.card ≤ sourceCount) :
    Fintype.card υ ≤ physicalCount ∧
    2 * (J.card + K.card) ≤ 2 * sourceCount ∧
    middleCollectorNativeCount physicalCount = 8 * (physicalCount + 8) + 1 + physicalCount + 32 :=
  ⟨hPhysical, Nat.mul_le_mul_left 2 hSources, rfl⟩

end ContinuousRectangleTilings
