import Theorems.RectangleTilingsCollectorPhaseSlotReadback

/-! Stitch the positive actual phase slots into one central processor,
retaining only the portions of the literal two-ended bridges in it. -/

set_option autoImplicit false
set_option maxHeartbeats 3000000

namespace ContinuousRectangleTilings.StraightMovieBridge

open ProjectedArray
open scoped Classical

variable {M : ℕ+} {movie : Fin 4} {ι κ : Type} {P : Finset (Box 4)} {start finish : ℤ}

theorem tile_twoEndedCollector_of_phaseSlots
    (hP : TwoAxisCondition P) (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ))
    (C : LiteralMovieChronology start finish M) (hCount : C.count = 3 * (M : ℕ))
    (base physical : Finset (Site 3))
    (J : Finset ι) (X : ι → StraightMovieBridge M movie)
    (K : Finset κ) (Y : κ → StraightMovieBridge M movie) :
    let all := J.disjSum K
    let terminal := Sum.elim (fun p => (X p).incoming) (fun q => (Y q).outgoing)
    let receive := fun p => (collectorPhaseIndex M (X p).incoming.phaseGroup).val
    let emit := fun q => (collectorPhaseIndex M (Y q).outgoing.phaseGroup).val
    (((all : Set (ι ⊕ κ))).PairwiseDisjoint fun p => (terminal p).movieCells) →
    finiteRegionCharge P (all.biUnion (fun p => (terminal p).movieCells)) = 0 →
    finiteRegionCharge (deleteAxisPalette P movie) (base \ physical) = 0 →
    (∀ p ∈ J, (X p).outgoing.footprint.finsetCells ⊆ base \ physical) →
    (∀ q ∈ K, (Y q).outgoing.footprint.finsetCells ⊆ base \ physical) →
    ((J : Set ι).PairwiseDisjoint fun p => (X p).outgoing.footprint.finsetCells) →
    ((K : Set κ).PairwiseDisjoint fun p => (Y p).outgoing.footprint.finsetCells) →
    (∀ p ∈ J, ∀ q ∈ K, Disjoint (X p).outgoing.footprint.finsetCells (Y q).outgoing.footprint.finsetCells) →
    (∀ p ∈ J, (X p).cut ≤ start ∧ (X p).arrival = (C.cell (receive p)).lower ∧
      (X p).arrivalWidth ≤ (C.cell (receive p)).width) →
    (∀ q ∈ K, (Y q).cut = (C.cell (emit q)).upper ∧ finish ≤ (Y q).arrival ∧
      (Y q).outgoing.width ≤ (C.cell (emit q)).width) →
    (∀ r : CollectorPhaseGroup M, let k := (collectorPhaseIndex M r).val
      let group := all.filter (fun p => (terminal p).phaseGroup = r)
      let old := physical ∪ continuingCollectorLanes J X receive K Y emit k
      finiteRegionCharge (deleteAxisPalette P movie) (base \ old) = 0 →
      (∀ level : ℤ, let active := group.filter (fun p => (terminal p).normalStart ≤ level ∧
          level < (terminal p).normalStart + ((terminal p).normalLength : ℤ))
        finiteRegionCharge (deleteAxisPalette P (movie.succAbove r.1))
          (active.biUnion fun p => (terminal p).crossSection) = 0) →
      FiniteRegionTiling P (extrudedRegion movie (C.cell k).lower (C.cell k).width (base \ old) \
        group.biUnion (fun p => (terminal p).movieCells))) →
    let bridges := (J.biUnion fun p => (X p).cells) ∪ (K.biUnion fun q => (Y q).cells)
    let reserve := bridges.filter (fun u => start ≤ u movie ∧ u movie < finish)
    reserve ⊆ extrudedRegion movie start C.height (base \ physical) ∧
      FiniteRegionTiling P (extrudedRegion movie start C.height (base \ physical) \ reserve) := by
  intro all terminal receive emit hTerminal hZero hRaw hJ hK hSepJ hSepK hCross hTimeL hTimeR fill bridges reserve
  let inputIndex (p : ι) : Fin C.count :=
    ⟨receive p, hCount.symm ▸ (collectorPhaseIndex M (X p).incoming.phaseGroup).isLt⟩
  let outputIndex (q : κ) : Fin C.count :=
    ⟨emit q, hCount.symm ▸ (collectorPhaseIndex M (Y q).outgoing.phaseGroup).isLt⟩
  have hSlab (k : ℕ) (hk : k < C.count) :
      FiniteRegionTiling P (extrudedRegion movie (C.cell k).lower (C.cell k).width
        (base \ (physical ∪ continuingCollectorLanes J X receive K Y emit k)) \
          activeCollectorClips J X receive K Y emit k) := by
    obtain ⟨r, hr, _⟩ := collectorPhaseIndex_exactly_once M k (hCount ▸ hk)
    subst k
    obtain ⟨hRead, hActive⟩ := twoEndedCollector_phaseSlot_neutral hP hM J X K Y hTerminal hZero r
    have hDomain := continuingCollectorLanes_projected_neutral hP hM J X receive K Y emit base physical
      hRaw hJ hK hSepJ hSepK hCross (collectorPhaseIndex M r).val
    rw [hRead]
    exact fill r hDomain hActive
  have hPositive := tile_twoEndedCollector_residual C base physical J X inputIndex K Y outputIndex
    (fun p hp => (hTimeL p hp).1) (fun p hp => (hTimeL p hp).2.1) (fun p hp => (hTimeL p hp).2.2)
    (fun q hq => (hTimeR q hq).1) (fun q hq => (hTimeR q hq).2.1) (fun q hq => (hTimeR q hq).2.2) hSlab
  have projected_of_bridge (V : StraightMovieBridge M movie) (u : Site 4) (h : u ∈ V.cells) :
      movie.removeNth u ∈ V.outgoing.footprint.finsetCells := by
    rw [V.exactCells] at h
    exact ((mem_extrudedRegion _ _ _ _ _).mp h).2.2
  refine ⟨?_, ?_⟩
  · intro u hu
    obtain ⟨h, hl, hh⟩ := Finset.mem_filter.mp hu
    apply (mem_extrudedRegion _ _ _ _ _).mpr
    refine ⟨hl, by have hw := C.height_cast; omega, ?_⟩
    rcases Finset.mem_union.mp h with h | h
    · obtain ⟨p, hp, hu⟩ := Finset.mem_biUnion.mp h
      exact hJ p hp (projected_of_bridge (X p) u hu)
    · obtain ⟨q, hq, hu⟩ := Finset.mem_biUnion.mp h
      exact hK q hq (projected_of_bridge (Y q) u hu)
  · change FiniteRegionTiling P (extrudedRegion movie start C.height (base \ physical) \
      bridges.filter (fun u => start ≤ u movie ∧ u movie < finish))
    rw [← C.residual_movie_clip_eq movie (base \ physical) bridges]
    exact hPositive

end ContinuousRectangleTilings.StraightMovieBridge

