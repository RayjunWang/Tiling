import Theorems.RectangleTilingsActiveCollectorRegistryGuards

/-! Exact movie-time bounds of the original forward and backward terminals
in their actual collector phase. No common terminal height is assumed. -/

set_option autoImplicit false
set_option maxHeartbeats 2500000
noncomputable section
namespace ContinuousRectangleTilings
open StraightMovieBridge
open scoped Classical

theorem actualCollector_active_terminal_times {ι κ : Type} {M : ℕ+} {movie : Fin 4} {start finish : ℤ}
    (C : LiteralMovieChronology start finish M)
    (J : Finset ι) (X : ι → StraightMovieBridge M movie)
    (K : Finset κ) (Y : κ → StraightMovieBridge M movie)
    (hLeft : ∀ p ∈ J, (X p).arrival = (C.cell (actualCollectorReceive X p)).lower ∧
      (X p).arrivalWidth ≤ (C.cell (actualCollectorReceive X p)).width)
    (hRight : ∀ p ∈ K, (Y p).cut = (C.cell (actualCollectorEmit Y p)).upper ∧
      (Y p).outgoing.width ≤ (C.cell (actualCollectorEmit Y p)).width)
    (r : CollectorPhaseGroup M) :
    ∀ p ∈ (J.disjSum K).filter (fun p => (actualCollectorTerminal X Y p).phaseGroup = r),
      let cell := C.cell (collectorPhaseIndex M r).val
      cell.lower ≤ (actualCollectorTerminal X Y p).start ∧
      (actualCollectorTerminal X Y p).start + ((actualCollectorTerminal X Y p).width : ℤ) ≤
        cell.lower + (cell.width : ℤ) ∧
      (if actualCollectorUpper p then
        (actualCollectorTerminal X Y p).start + ((actualCollectorTerminal X Y p).width : ℤ) =
          cell.lower + (cell.width : ℤ)
       else (actualCollectorTerminal X Y p).start = cell.lower) := by
  intro p hp cell
  obtain ⟨hp, hPhase⟩ := Finset.mem_filter.mp hp
  have hCell := cell.width_cast
  cases p with
  | inl p =>
    change (X p).incoming.phaseGroup = r at hPhase
    have hIndex : actualCollectorReceive X p = (collectorPhaseIndex M r).val := by
      unfold actualCollectorReceive
      rw [hPhase]
    obtain ⟨hFace, hWidth⟩ := hLeft p (Finset.inl_mem_disjSum.mp hp)
    rw [hIndex] at hFace hWidth
    change (X p).arrival = cell.lower at hFace
    change (X p).arrivalWidth ≤ cell.width at hWidth
    change cell.lower ≤ (X p).arrival ∧ (X p).arrival + ((X p).arrivalWidth : ℤ) ≤
      cell.lower + (cell.width : ℤ) ∧ (X p).arrival = cell.lower
    have hw := Int.ofNat_le.mpr hWidth
    exact ⟨hFace.ge, by omega, hFace⟩
  | inr p =>
    change (Y p).outgoing.phaseGroup = r at hPhase
    have hIndex : actualCollectorEmit Y p = (collectorPhaseIndex M r).val := by
      unfold actualCollectorEmit
      rw [hPhase]
    obtain ⟨hFace, hWidth⟩ := hRight p (Finset.inr_mem_disjSum.mp hp)
    rw [hIndex] at hFace hWidth
    change (Y p).outgoing.width ≤ cell.width at hWidth
    change cell.lower ≤ (Y p).outgoing.start ∧
      (Y p).outgoing.start + ((Y p).outgoing.width : ℤ) ≤ cell.lower + (cell.width : ℤ) ∧
      (Y p).outgoing.start + ((Y p).outgoing.width : ℤ) = cell.lower + (cell.width : ℤ)
    change (Y p).outgoing.start + ((Y p).outgoing.width : ℤ) = cell.upper at hFace
    have hw := Int.ofNat_le.mpr hWidth
    exact ⟨by omega, by omega, by omega⟩

end ContinuousRectangleTilings
