import Theorems.RectangleTilingsScheduledStreamPhase
import Theorems.RectangleTilingsPhaseTransportWindow

/-! A single phase window contains all its exact scheduled stream intervals. -/

set_option autoImplicit false
set_option maxHeartbeats 2450000
noncomputable section

namespace ContinuousRectangleTilings.PeriodicMovieClip

variable {M : ℕ+} {movie : Fin 4}

theorem exists_scheduledPhaseWindow {ι : Type*}
    (I : Finset ι) (X : ι → PeriodicMovieClip M movie)
    (r : CollectorPhaseGroup M) (pad : ℕ) (a b : ℤ)
    (hSize : 2 * ((pad : ℤ) + (M : ℤ)) < b - a)
    (hMargin : ∀ p ∈ I, (X p).phaseGroup = r →
      ((X p).footprint.lower r.1 = a ∨ (pad : ℤ) + (M : ℤ) ≤ (X p).footprint.lower r.1 - a) ∧
      ((X p).footprint.upper r.1 = b ∨ (pad : ℤ) + (M : ℤ) ≤ b - (X p).footprint.upper r.1)) :
    ∃ lo hi : ℤ, ∃ blocks : ℕ,
      a ≤ lo ∧ hi ≤ b ∧ 0 < blocks ∧ hi = lo + ((blocks * (M : ℕ) : ℕ) : ℤ) ∧
      lo ≡ (r.2.val : ℤ) [ZMOD (M : ℤ)] ∧ hi ≡ (r.2.val : ℤ) [ZMOD (M : ℤ)] ∧
      lo - a < (pad : ℤ) + (M : ℤ) ∧ b - hi < (pad : ℤ) + (M : ℤ) ∧
      ∀ p ∈ I, (X p).phaseGroup = r →
        lo ≤ (X p).normalStart ∧ (X p).normalStart + ((X p).normalLength : ℤ) ≤ hi := by
  obtain ⟨lo, hi, blocks, hlo, hhi, hpos, hBlocks, hPhaseLo, hPhaseHi, _, _, hCapLo, hCapHi, contain⟩ :=
    exists_phaseTransportWindow M pad (r.2.val : ℤ) a b hSize
  refine ⟨lo, hi, blocks, hlo, hhi, hpos, hBlocks, hPhaseLo, hPhaseHi, hCapLo, hCapHi, ?_⟩
  intro p hp hGroup
  have hn : (X p).normal = r.1 := congrArg Prod.fst hGroup
  have hNormStart : (X p).normalStart = (X p).footprint.lower r.1 := by simp [normalStart, hn]
  have hNormEnd : (X p).normalStart + ((X p).normalLength : ℤ) = (X p).footprint.upper r.1 := by
    rw [(X p).normalLength_cast, add_sub_cancel, hn]
  have hPhase := ((X p).phaseGroup_eq_iff r).mp hGroup
  have hNormalPeriod : (M : ℤ) ∣ (X p).footprint.upper r.1 - (X p).footprint.lower r.1 := by
    simpa only [hn] using (X p).periodic
  have hPhaseLast : (X p).footprint.upper r.1 ≡ (r.2.val : ℤ) [ZMOD (M : ℤ)] := by
    have hStep : (X p).footprint.lower r.1 ≡ (X p).footprint.upper r.1 [ZMOD (M : ℤ)] :=
      Int.modEq_iff_dvd.mpr hNormalPeriod
    exact hStep.symm.trans (hNormStart ▸ hPhase.2)
  rw [hNormEnd, hNormStart]
  exact contain _ _ (hNormStart ▸ hPhase.2) hPhaseLast (hMargin p hp hGroup).1 (hMargin p hp hGroup).2

end ContinuousRectangleTilings.PeriodicMovieClip
