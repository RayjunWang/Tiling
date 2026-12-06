import Theorems.RectangleTilingsActualConstructedCollectorPhase

/-! An active terminal is not one of the continuing lanes in the same
literal collector phase. Thus true global source separation gives the
required raw-to-active-terminal guard without any self-separation premise. -/

set_option autoImplicit false
set_option maxHeartbeats 3000000
noncomputable section
namespace ContinuousRectangleTilings
open StraightMovieBridge
open scoped Classical

theorem actualCollector_active_not_continuing {ι κ : Type} {M : ℕ+} {movie : Fin 4}
    (J : Finset ι) (X : ι → StraightMovieBridge M movie)
    (K : Finset κ) (Y : κ → StraightMovieBridge M movie) (r : CollectorPhaseGroup M)
    (p : ι ⊕ κ) (hActive : (actualCollectorTerminal X Y p).phaseGroup = r) :
    p ∉ actualCollectorContinuingIndex J X K Y r := by
  intro h
  cases p with
  | inl p =>
    have hp := (Finset.mem_filter.mp (Finset.inl_mem_disjSum.mp h)).2
    change (collectorPhaseIndex M r).val < (collectorPhaseIndex M (X p).incoming.phaseGroup).val at hp
    change (X p).incoming.phaseGroup = r at hActive
    rw [hActive] at hp
    omega
  | inr p =>
    have hp := (Finset.mem_filter.mp (Finset.inr_mem_disjSum.mp h)).2
    change (collectorPhaseIndex M (Y p).outgoing.phaseGroup).val < (collectorPhaseIndex M r).val at hp
    change (Y p).outgoing.phaseGroup = r at hActive
    rw [hActive] at hp
    omega

theorem actualCollector_continuing_active_disjoint {ι κ : Type} {M : ℕ+} {movie : Fin 4}
    (J : Finset ι) (X : ι → StraightMovieBridge M movie)
    (K : Finset κ) (Y : κ → StraightMovieBridge M movie) (r : CollectorPhaseGroup M) :
    Disjoint (actualCollectorContinuingIndex J X K Y r)
      ((J.disjSum K).filter fun p => (actualCollectorTerminal X Y p).phaseGroup = r) := by
  apply Finset.disjoint_left.mpr
  intro p hp hq
  exact actualCollector_active_not_continuing J X K Y r p (Finset.mem_filter.mp hq).2 hp

theorem actualCollector_raw_active_guard {ι κ : Type} {M : ℕ+} {movie : Fin 4}
    (J : Finset ι) (X : ι → StraightMovieBridge M movie)
    (K : Finset κ) (Y : κ → StraightMovieBridge M movie) (r : CollectorPhaseGroup M) (guard : ℤ)
    (hGuard : (J.disjSum K : Set (ι ⊕ κ)).Pairwise fun p q =>
      (continuingLaneClip X Y p).footprint.SeparatedBy (continuingLaneClip X Y q).footprint guard) :
    ∀ p ∈ actualCollectorContinuingIndex J X K Y r,
      ∀ q ∈ (J.disjSum K).filter (fun p => (actualCollectorTerminal X Y p).phaseGroup = r),
        (continuingLaneClip X Y p).footprint.SeparatedBy (actualCollectorTerminal X Y q).footprint guard := by
  intro p hp q hq
  have hpAll := continuingLaneIndex_subset J (actualCollectorReceive X) K (actualCollectorEmit Y)
    (collectorPhaseIndex M r).val hp
  have hqAll := (Finset.mem_filter.mp hq).1
  have hne : p ≠ q := by
    intro he
    subst q
    exact actualCollector_active_not_continuing J X K Y r p (Finset.mem_filter.mp hq).2 hp
  have h := hGuard hpAll hqAll hne
  cases q <;> exact h

theorem actualCollector_raw_registry_guard {ι κ υ : Type} [Fintype υ] {M : ℕ+} {movie : Fin 4}
    (J : Finset ι) (X : ι → StraightMovieBridge M movie)
    (K : Finset κ) (Y : κ → StraightMovieBridge M movie) (r : CollectorPhaseGroup M)
    (boxes : υ → HalfOpenLatticeBox 3) (guard : ℤ)
    (hGuard : (J.disjSum K : Set (ι ⊕ κ)).Pairwise fun p q =>
      (continuingLaneClip X Y p).footprint.SeparatedBy (continuingLaneClip X Y q).footprint guard)
    (hPhysical : ∀ p ∈ actualCollectorContinuingIndex J X K Y r, ∀ i,
      (continuingLaneClip X Y p).footprint.SeparatedBy (boxes i) guard) :
    ∀ p ∈ actualCollectorContinuingIndex J X K Y r,
      ∀ q ∈ (Finset.univ : Finset υ).disjSum
        ((J.disjSum K).filter (fun p => (actualCollectorTerminal X Y p).phaseGroup = r)),
      (continuingLaneClip X Y p).footprint.SeparatedBy
        (Sum.elim boxes (fun b => (actualCollectorTerminal X Y b).footprint) q) guard := by
  intro p hp q hq
  cases q with
  | inl i => exact hPhysical p hp i
  | inr q => exact actualCollector_raw_active_guard J X K Y r guard hGuard p hp q (Finset.inr_mem_disjSum.mp hq)

end ContinuousRectangleTilings
