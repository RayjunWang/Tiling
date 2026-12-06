import Theorems.RectangleTilingsCollectorContinuingNeutral
import Theorems.RectangleTilingsScheduledPhaseWindow

/-! On each actual collector slot both directions belong to the same
normal/residue group. Their neutrality uses the whole true family charge. -/

set_option autoImplicit false
set_option maxHeartbeats 2100000

namespace ContinuousRectangleTilings.StraightMovieBridge

open ProjectedArray
open scoped Classical

variable {M : ℕ+} {movie : Fin 4} {ι κ : Type}

theorem activeCollectorClips_eq_phaseGroup
    (J : Finset ι) (X : ι → StraightMovieBridge M movie)
    (K : Finset κ) (Y : κ → StraightMovieBridge M movie) (r : CollectorPhaseGroup M) :
    let terminal := Sum.elim (fun p => (X p).incoming) (fun q => (Y q).outgoing)
    let receive := fun p => (collectorPhaseIndex M (X p).incoming.phaseGroup).val
    let emit := fun q => (collectorPhaseIndex M (Y q).outgoing.phaseGroup).val
    activeCollectorClips J X receive K Y emit (collectorPhaseIndex M r).val =
      ((J.disjSum K).filter (fun p => (terminal p).phaseGroup = r)).biUnion
        (fun p => (terminal p).movieCells) := by
  intro terminal receive emit
  have hJ (p : ι) : (collectorPhaseIndex M r).val = receive p ↔ (X p).incoming.phaseGroup = r := by
    constructor
    · intro h
      exact (collectorPhaseIndex_injective M h).symm
    · intro h
      change _ = (collectorPhaseIndex M (X p).incoming.phaseGroup).val
      rw [h]
  have hK (p : κ) : (collectorPhaseIndex M r).val = emit p ↔ (Y p).outgoing.phaseGroup = r := by
    constructor
    · intro h
      exact (collectorPhaseIndex_injective M h).symm
    · intro h
      change _ = (collectorPhaseIndex M (Y p).outgoing.phaseGroup).val
      rw [h]
  ext u
  simp only [activeCollectorClips, Finset.mem_union, Finset.mem_biUnion, Finset.mem_filter, hJ, hK]
  constructor
  · rintro (⟨p, hp, hu⟩ | ⟨q, hq, hu⟩)
    · exact ⟨Sum.inl p, ⟨Finset.inl_mem_disjSum.mpr hp.1, hp.2⟩, hu⟩
    · exact ⟨Sum.inr q, ⟨Finset.inr_mem_disjSum.mpr hq.1, hq.2⟩, hu⟩
  · rintro ⟨p, hp, hu⟩
    cases p with
    | inl p => exact Or.inl ⟨p, ⟨Finset.inl_mem_disjSum.mp hp.1, hp.2⟩, hu⟩
    | inr p => exact Or.inr ⟨p, ⟨Finset.inr_mem_disjSum.mp hp.1, hp.2⟩, hu⟩

theorem twoEndedCollector_phaseSlot_neutral
    {P : Finset (Box 4)} (hP : TwoAxisCondition P)
    (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ))
    (J : Finset ι) (X : ι → StraightMovieBridge M movie)
    (K : Finset κ) (Y : κ → StraightMovieBridge M movie) :
    let I := J.disjSum K
    let terminal := Sum.elim (fun p => (X p).incoming) (fun q => (Y q).outgoing)
    let receive := fun p => (collectorPhaseIndex M (X p).incoming.phaseGroup).val
    let emit := fun q => (collectorPhaseIndex M (Y q).outgoing.phaseGroup).val
    ((I : Set (ι ⊕ κ)).PairwiseDisjoint fun p => (terminal p).movieCells) →
    finiteRegionCharge P (I.biUnion (fun p => (terminal p).movieCells)) = 0 →
    ∀ (r : CollectorPhaseGroup M), let group := I.filter (fun p => (terminal p).phaseGroup = r)
      activeCollectorClips J X receive K Y emit (collectorPhaseIndex M r).val =
        group.biUnion (fun p => (terminal p).movieCells) ∧
      ∀ level : ℤ,
      let active := group.filter (fun p => (terminal p).normalStart ≤ level ∧
        level < (terminal p).normalStart + ((terminal p).normalLength : ℤ))
      finiteRegionCharge (deleteAxisPalette P (movie.succAbove r.1))
        (active.biUnion fun p => (terminal p).crossSection) = 0 := by
  intro I terminal receive emit hApart hZero r group
  exact ⟨activeCollectorClips_eq_phaseGroup J X K Y r,
    fun level => PeriodicMovieClip.scheduledPhaseSlice_neutral hP hM I terminal hApart hZero r level⟩

end ContinuousRectangleTilings.StraightMovieBridge

