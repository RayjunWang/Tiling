import Theorems.RectangleTilingsTwoEndedCollector

/-! Exact two-ended collector reserves and positive slab assembly. -/

set_option autoImplicit false
set_option maxHeartbeats 3400000
noncomputable section

namespace ContinuousRectangleTilings

open scoped Classical

namespace LiteralMovieChronology

variable {start finish : ℤ} {M : ℕ+} (C : LiteralMovieChronology start finish M)

theorem stationary_extrusion_cell_readback (movie : Fin 4) (physical : Finset (Site 3))
    (k : ℕ) (hk : k < C.count) :
    (extrudedRegion movie start C.height physical).filter
        (fun u => (C.cell k).lower ≤ u movie ∧ u movie < (C.cell k).upper) =
      extrudedRegion movie (C.cell k).lower (C.cell k).width physical := by
  ext u
  have hBounds := C.cell_bounds hk
  have hTotal := C.height_cast
  have hWidth := (C.cell k).width_cast
  simp only [Finset.mem_filter, mem_extrudedRegion]
  constructor
  · rintro ⟨⟨_, _, hp⟩, hl, hu⟩
    exact ⟨hl, by omega, hp⟩
  · rintro ⟨hl, hu, hp⟩
    exact ⟨⟨by omega, by omega, hp⟩, hl, by omega⟩

/-- Literal chronology slabs are disjoint, including at their shared
half-open faces. This statement also supports a zero-cell chronology. -/
theorem slabs_pairwiseDisjoint (movie : Fin 4) (base : Finset (Site 3)) :
    ((Finset.range C.count : Finset ℕ) : Set ℕ).PairwiseDisjoint
      (fun k => extrudedRegion movie (C.cell k).lower (C.cell k).width base) := by
  intro k hk j hj hn
  have hk' := Finset.mem_range.mp hk
  have hj' := Finset.mem_range.mp hj
  apply Finset.disjoint_left.mpr
  intro u hu hv
  have hku := (mem_extrudedRegion _ _ _ _ _).mp hu
  have hju := (mem_extrudedRegion _ _ _ _ _).mp hv
  have hkw := (C.cell k).width_cast
  have hjw := (C.cell j).width_cast
  rcases lt_or_gt_of_ne hn with hkj | hjk
  · have he : (C.cell k).upper ≤ (C.cell j).lower := by
      rw [C.cell_upper hk', C.cell_lower hj']
      exact C.cut_mono (by omega) hj'.le
    omega
  · have he : (C.cell j).upper ≤ (C.cell k).lower := by
      rw [C.cell_upper hj', C.cell_lower hk']
      exact C.cut_mono (by omega) hk'.le
    omega

/-- Positive complements glue directly over the actual disjoint
slabs. No periodic-height join or nonempty-chronology hypothesis is
needed because every cell has empty array interfaces. -/
theorem tile_cell_complements {P : Finset (Box 4)} (movie : Fin 4)
    (base : Finset (Site 3)) (reserved : Finset (Site 4))
    (hPositive : ∀ k < C.count, FiniteRegionTiling P
      (extrudedRegion movie (C.cell k).lower (C.cell k).width base \ reserved)) :
    FiniteRegionTiling P (extrudedRegion movie start C.height base \ reserved) := by
  have hCover : (Finset.range C.count).biUnion
      (fun k => extrudedRegion movie (C.cell k).lower (C.cell k).width base \ reserved) =
      extrudedRegion movie start C.height base \ reserved := by
    rw [show extrudedRegion movie start C.height base =
      (Finset.range C.count).biUnion (fun k => extrudedRegion movie (C.cell k).lower (C.cell k).width base)
      from (C.slab_biUnion movie base).symm]
    ext u
    simp only [Finset.mem_biUnion, Finset.mem_sdiff]
    aesop
  rw [← hCover]
  apply FiniteRegionTiling.biUnion
  · intro k hk j hj hn
    exact (C.slabs_pairwiseDisjoint movie base hk hj hn).mono Finset.sdiff_subset Finset.sdiff_subset
  · intro k hk
    exact hPositive k (Finset.mem_range.mp hk)

theorem residual_movie_clip_eq (movie : Fin 4) (base : Finset (Site 3))
    (reserved : Finset (Site 4)) :
    extrudedRegion movie start C.height base \ reserved =
      extrudedRegion movie start C.height base \
        reserved.filter (fun u => start ≤ u movie ∧ u movie < finish) := by
  ext u
  have hHeight := C.height_cast
  have he : start + (C.height : ℤ) = finish := by omega
  simp only [Finset.mem_sdiff, Finset.mem_filter, mem_extrudedRegion, he]
  tauto

end LiteralMovieChronology

namespace StraightMovieBridge

variable {M : ℕ+} {movie : Fin 4} {start finish : ℤ}
variable {ι β : Type*}

def continuingCollectorLanes (J : Finset ι) (X : ι → StraightMovieBridge M movie)
    (receive : ι → ℕ) (K : Finset β) (Y : β → StraightMovieBridge M movie) (emit : β → ℕ)
    (k : ℕ) : Finset (Site 3) :=
  (J.filter (fun p => k < receive p)).biUnion (fun p => (X p).outgoing.footprint.finsetCells) ∪
    (K.filter (fun p => emit p < k)).biUnion (fun p => (Y p).outgoing.footprint.finsetCells)

def activeCollectorClips (J : Finset ι) (X : ι → StraightMovieBridge M movie)
    (receive : ι → ℕ) (K : Finset β) (Y : β → StraightMovieBridge M movie) (emit : β → ℕ)
    (k : ℕ) : Finset (Site 4) :=
  (J.filter (fun p => k = receive p)).biUnion (fun p => (X p).incoming.movieCells) ∪
    (K.filter (fun p => k = emit p)).biUnion (fun p => (Y p).outgoing.movieCells)

def twoEndedCollectorReserve (C : LiteralMovieChronology start finish M) (physical : Finset (Site 3))
    (J : Finset ι) (X : ι → StraightMovieBridge M movie) (receive : ι → Fin C.count)
    (K : Finset β) (Y : β → StraightMovieBridge M movie) (emit : β → Fin C.count)
    (k : ℕ) : Finset (Site 4) :=
  extrudedRegion movie (C.cell k).lower (C.cell k).width
      (physical ∪ continuingCollectorLanes J X (fun p => (receive p).val) K Y (fun p => (emit p).val) k) ∪
    activeCollectorClips J X (fun p => (receive p).val) K Y (fun p => (emit p).val) k

/-- On each actual slab, the global physical and two-ended bridge
reserve is exactly its fixed physical extrusion, continuing lanes, and
the two actual endpoint clip families processed on that slab. -/
theorem twoEndedCollectorReserve_readback (C : LiteralMovieChronology start finish M)
    (physical : Finset (Site 3))
    (J : Finset ι) (X : ι → StraightMovieBridge M movie) (receive : ι → Fin C.count)
    (K : Finset β) (Y : β → StraightMovieBridge M movie) (emit : β → Fin C.count)
    (hCut : ∀ p ∈ J, (X p).cut ≤ start)
    (hArrival : ∀ p ∈ J, (X p).arrival = (C.cell (receive p).val).lower)
    (hFit : ∀ p ∈ J, (X p).arrivalWidth ≤ (C.cell (receive p).val).width)
    (hReverseCut : ∀ p ∈ K, (Y p).cut = (C.cell (emit p).val).upper)
    (hReverseArrival : ∀ p ∈ K, finish ≤ (Y p).arrival)
    (hReverseFit : ∀ p ∈ K, (Y p).outgoing.width ≤ (C.cell (emit p).val).width)
    (k : ℕ) (hk : k < C.count) :
    (extrudedRegion movie start C.height physical ∪
      ((J.biUnion fun p => (X p).cells) ∪ (K.biUnion fun p => (Y p).cells))).filter
        (fun u => (C.cell k).lower ≤ u movie ∧ u movie < (C.cell k).upper) =
      twoEndedCollectorReserve C physical J X receive K Y emit k := by
  rw [Finset.filter_union, Finset.filter_union,
    C.stationary_extrusion_cell_readback movie physical k hk,
    collectorBridgeFamily_readback J X C receive hCut hArrival hFit k hk,
    reverseCollectorBridgeFamily_readback K Y C emit hReverseCut hReverseArrival hReverseFit k hk]
  unfold twoEndedCollectorReserve continuingCollectorLanes activeCollectorClips
  ext u
  simp only [Finset.mem_union, mem_extrudedRegion]
  tauto

/-- The cell reserves retain exactly the restriction of the original
physical and bridge unions to the whole collector interval. In
particular neither an outgoing tail outside the collector nor any clip
at its excluded final face is accidentally retained. -/
theorem twoEndedCollectorReserve_biUnion (C : LiteralMovieChronology start finish M)
    (physical : Finset (Site 3))
    (J : Finset ι) (X : ι → StraightMovieBridge M movie) (receive : ι → Fin C.count)
    (K : Finset β) (Y : β → StraightMovieBridge M movie) (emit : β → Fin C.count)
    (hCut : ∀ p ∈ J, (X p).cut ≤ start)
    (hArrival : ∀ p ∈ J, (X p).arrival = (C.cell (receive p).val).lower)
    (hFit : ∀ p ∈ J, (X p).arrivalWidth ≤ (C.cell (receive p).val).width)
    (hReverseCut : ∀ p ∈ K, (Y p).cut = (C.cell (emit p).val).upper)
    (hReverseArrival : ∀ p ∈ K, finish ≤ (Y p).arrival)
    (hReverseFit : ∀ p ∈ K, (Y p).outgoing.width ≤ (C.cell (emit p).val).width) :
    (Finset.range C.count).biUnion (twoEndedCollectorReserve C physical J X receive K Y emit) =
      (extrudedRegion movie start C.height physical ∪
        ((J.biUnion fun p => (X p).cells) ∪ (K.biUnion fun p => (Y p).cells))).filter
          (fun u => start ≤ u movie ∧ u movie < finish) := by
  ext u
  constructor
  · intro hu
    obtain ⟨k, hk, hu⟩ := Finset.mem_biUnion.mp hu
    have hk' := Finset.mem_range.mp hk
    rw [← twoEndedCollectorReserve_readback C physical J X receive K Y emit
      hCut hArrival hFit hReverseCut hReverseArrival hReverseFit k hk'] at hu
    obtain ⟨hGlobal, hl, hh⟩ := Finset.mem_filter.mp hu
    have hb := C.cell_bounds hk'
    exact Finset.mem_filter.mpr ⟨hGlobal, hb.1.trans hl, hh.trans_le hb.2⟩
  · intro hu
    obtain ⟨hGlobal, hl, hh⟩ := Finset.mem_filter.mp hu
    obtain ⟨k, hk, hkl, hkh⟩ := C.exists_cell hl hh
    refine Finset.mem_biUnion.mpr ⟨k, Finset.mem_range.mpr hk, ?_⟩
    rw [← twoEndedCollectorReserve_readback C physical J X receive K Y emit
      hCut hArrival hFit hReverseCut hReverseArrival hReverseFit k hk]
    exact Finset.mem_filter.mpr ⟨hGlobal, hkl, hkh⟩

/-- The local positive phase fillers see exactly the physical and
continuing-lane complement, with the active original clips removed.
Their disjoint literal slabs tile the whole collector residual outside
the complete two-ended bridge union. No supplied global tiling is used. -/
theorem tile_twoEndedCollector_residual {P : Finset (Box 4)}
    (C : LiteralMovieChronology start finish M) (base physical : Finset (Site 3))
    (J : Finset ι) (X : ι → StraightMovieBridge M movie) (receive : ι → Fin C.count)
    (K : Finset β) (Y : β → StraightMovieBridge M movie) (emit : β → Fin C.count)
    (hCut : ∀ p ∈ J, (X p).cut ≤ start)
    (hArrival : ∀ p ∈ J, (X p).arrival = (C.cell (receive p).val).lower)
    (hFit : ∀ p ∈ J, (X p).arrivalWidth ≤ (C.cell (receive p).val).width)
    (hReverseCut : ∀ p ∈ K, (Y p).cut = (C.cell (emit p).val).upper)
    (hReverseArrival : ∀ p ∈ K, finish ≤ (Y p).arrival)
    (hReverseFit : ∀ p ∈ K, (Y p).outgoing.width ≤ (C.cell (emit p).val).width)
    (hLocal : ∀ k < C.count, FiniteRegionTiling P
      (extrudedRegion movie (C.cell k).lower (C.cell k).width
          (base \ (physical ∪ continuingCollectorLanes J X (fun p => (receive p).val)
            K Y (fun p => (emit p).val) k)) \
        activeCollectorClips J X (fun p => (receive p).val) K Y (fun p => (emit p).val) k)) :
    FiniteRegionTiling P
      (extrudedRegion movie start C.height (base \ physical) \
        ((J.biUnion fun p => (X p).cells) ∪ (K.biUnion fun p => (Y p).cells))) := by
  let reserved := extrudedRegion movie start C.height physical ∪
    ((J.biUnion fun p => (X p).cells) ∪ (K.biUnion fun p => (Y p).cells))
  have hCell (k : ℕ) (hk : k < C.count) :
      extrudedRegion movie (C.cell k).lower (C.cell k).width base \ reserved =
        extrudedRegion movie (C.cell k).lower (C.cell k).width
          (base \ (physical ∪ continuingCollectorLanes J X (fun p => (receive p).val)
            K Y (fun p => (emit p).val) k)) \
          activeCollectorClips J X (fun p => (receive p).val) K Y (fun p => (emit p).val) k := by
    have hRead := twoEndedCollectorReserve_readback C physical J X receive K Y emit
      hCut hArrival hFit hReverseCut hReverseArrival hReverseFit k hk
    change reserved.filter _ = twoEndedCollectorReserve C physical J X receive K Y emit k at hRead
    have hWidth : (C.cell k).lower + ((C.cell k).width : ℤ) = (C.cell k).upper := by
      have hw := (C.cell k).width_cast
      omega
    have hFilter : extrudedRegion movie (C.cell k).lower (C.cell k).width base \ reserved =
        extrudedRegion movie (C.cell k).lower (C.cell k).width base \ reserved.filter
          (fun u => (C.cell k).lower ≤ u movie ∧ u movie < (C.cell k).upper) := by
      ext u
      simp only [Finset.mem_sdiff, Finset.mem_filter, mem_extrudedRegion, hWidth]
      tauto
    rw [hFilter, hRead]
    ext u
    simp only [twoEndedCollectorReserve, Finset.mem_sdiff, Finset.mem_union, mem_extrudedRegion]
    tauto
  have hTile := C.tile_cell_complements movie base reserved (fun k hk => (hCell k hk).symm ▸ hLocal k hk)
  have hWhole : extrudedRegion movie start C.height base \ reserved =
      extrudedRegion movie start C.height (base \ physical) \
        ((J.biUnion fun p => (X p).cells) ∪ (K.biUnion fun p => (Y p).cells)) := by
    ext u
    simp only [reserved, Finset.mem_sdiff, Finset.mem_union, mem_extrudedRegion]
    tauto
  exact hWhole ▸ hTile

end StraightMovieBridge

end ContinuousRectangleTilings
