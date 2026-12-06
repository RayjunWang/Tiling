import Theorems.RectangleTilingsOnlineParkedLedger
import Theorems.RectangleTilingsCollectorResidualAssembly

/-! Literal reserve readback for parked lanes born online. Past lanes
are full stationary columns, the current batch keeps its whole output
clips, and future batches have no reserve in the cell. -/

set_option autoImplicit false
set_option maxHeartbeats 2800000
noncomputable section

namespace ContinuousRectangleTilings.OnlineParkedLedger

open scoped Classical

variable {ι : Type} [Fintype ι] {M : ℕ+} {movie : Fin 4} {start finish : ℤ}
    (C : LiteralMovieChronology start finish M) (birth : ι → Fin C.count)
    (X : ι → StraightMovieBridge M movie)

theorem bridge_cell_readback
    (hBornStart : ∀ p, (C.cell (birth p).val).lower ≤ (X p).outgoing.start)
    (hCut : ∀ p, (X p).cut = C.cut ((birth p).val + 1))
    (hArrival : ∀ p, finish ≤ (X p).arrival)
    (p : ι) (k : ℕ) (hk : k < C.count) :
    (X p).cells.filter (fun u => (C.cell k).lower ≤ u movie ∧ u movie < (C.cell k).upper) =
      if (birth p).val < k then
        extrudedRegion movie (C.cell k).lower (C.cell k).width (X p).outgoing.footprint.finsetCells
      else if (birth p).val = k then (X p).outgoing.movieCells else ∅ := by
  by_cases hp : (birth p).val < k
  · rw [if_pos hp]
    have hLo : (X p).cut ≤ (C.cell k).lower := by
      rw [hCut p, C.cell_lower hk]
      exact C.cut_mono (by omega) hk.le
    have hHi : (C.cell k).lower + ((C.cell k).width : ℤ) ≤ (X p).arrival := by
      have h := (C.cell k).width_cast
      have hb := (C.cell_bounds hk).2
      have ha := hArrival p
      omega
    have h := (X p).through_readback (C.cell k).lower (C.cell k).width hLo hHi
    have he : (C.cell k).lower + ((C.cell k).width : ℤ) = (C.cell k).upper := by
      have hw := (C.cell k).width_cast
      omega
    simpa only [he] using h
  · rw [if_neg hp]
    by_cases he : (birth p).val = k
    · rw [if_pos he]
      have hlo : (C.cell k).lower ≤ (X p).outgoing.start := by simpa only [he] using hBornStart p
      have hh : (X p).cut = (C.cell k).upper := by rw [hCut p, C.cell_upper hk, he]
      simpa only [hh] using (X p).departure_readback (C.cell k).lower hlo
    · rw [if_neg he]
      have hBefore : (C.cell k).upper ≤ (X p).outgoing.start := by
        have hBirth := hBornStart p
        rw [C.cell_lower (birth p).isLt] at hBirth
        rw [C.cell_upper hk]
        exact (C.cut_mono (by omega) (birth p).isLt.le).trans hBirth
      apply Finset.eq_empty_of_forall_notMem
      intro u hu
      obtain ⟨hu, _, hh⟩ := Finset.mem_filter.mp hu
      have hs := ((X p).movieCells_mem u).mp hu
      omega

theorem family_cell_readback
    (hBornStart : ∀ p, (C.cell (birth p).val).lower ≤ (X p).outgoing.start)
    (hCut : ∀ p, (X p).cut = C.cut ((birth p).val + 1))
    (hArrival : ∀ p, finish ≤ (X p).arrival)
    (k : ℕ) (hk : k < C.count) :
    (Finset.univ.biUnion fun p => (X p).cells).filter
        (fun u => (C.cell k).lower ≤ u movie ∧ u movie < (C.cell k).upper) =
      extrudedRegion movie (C.cell k).lower (C.cell k).width
        ((activeKeys birth k).biUnion fun p => (X p).outgoing.footprint.finsetCells) ∪
      (bornKeys birth k).biUnion (fun p => (X p).outgoing.movieCells) := by
  ext u
  constructor
  · intro hu
    obtain ⟨hu, hl, hh⟩ := Finset.mem_filter.mp hu
    obtain ⟨p, _, hu⟩ := Finset.mem_biUnion.mp hu
    have hp : u ∈ (X p).cells.filter
        (fun u => (C.cell k).lower ≤ u movie ∧ u movie < (C.cell k).upper) :=
      Finset.mem_filter.mpr ⟨hu, hl, hh⟩
    rw [bridge_cell_readback C birth X hBornStart hCut hArrival p k hk] at hp
    by_cases hb : (birth p).val < k
    · rw [if_pos hb] at hp
      obtain ⟨hlo, hhi, hf⟩ := (mem_extrudedRegion _ _ _ _ _).mp hp
      exact Finset.mem_union_left _ ((mem_extrudedRegion _ _ _ _ _).mpr ⟨hlo, hhi,
        Finset.mem_biUnion.mpr ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb⟩, hf⟩⟩)
    · rw [if_neg hb] at hp
      by_cases he : (birth p).val = k
      · rw [if_pos he] at hp
        exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
          ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩, hp⟩)
      · rw [if_neg he] at hp
        exact (Finset.notMem_empty u hp).elim
  · intro hu
    rcases Finset.mem_union.mp hu with hu | hu
    · obtain ⟨hl, hh, hf⟩ := (mem_extrudedRegion _ _ _ _ _).mp hu
      obtain ⟨p, hp, hf⟩ := Finset.mem_biUnion.mp hf
      have hb := (Finset.mem_filter.mp hp).2
      have hu : u ∈ (X p).cells.filter
          (fun u => (C.cell k).lower ≤ u movie ∧ u movie < (C.cell k).upper) := by
        rw [bridge_cell_readback C birth X hBornStart hCut hArrival p k hk, if_pos hb]
        exact (mem_extrudedRegion _ _ _ _ _).mpr ⟨hl, hh, hf⟩
      obtain ⟨hu, hl, hh⟩ := Finset.mem_filter.mp hu
      exact Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨p, Finset.mem_univ _, hu⟩, hl, hh⟩
    · obtain ⟨p, hp, hu⟩ := Finset.mem_biUnion.mp hu
      have hb := (Finset.mem_filter.mp hp).2
      have hn : ¬(birth p).val < k := by omega
      have hu' : u ∈ (X p).cells.filter
          (fun u => (C.cell k).lower ≤ u movie ∧ u movie < (C.cell k).upper) := by
        rw [bridge_cell_readback C birth X hBornStart hCut hArrival p k hk, if_neg hn, if_pos hb]
        exact hu
      obtain ⟨hu, hl, hh⟩ := Finset.mem_filter.mp hu'
      exact Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨p, Finset.mem_univ _, hu⟩, hl, hh⟩

theorem family_reserve_biUnion
    (hBornStart : ∀ p, (C.cell (birth p).val).lower ≤ (X p).outgoing.start)
    (hCut : ∀ p, (X p).cut = C.cut ((birth p).val + 1))
    (hArrival : ∀ p, finish ≤ (X p).arrival) :
    (Finset.range C.count).biUnion (fun k =>
      extrudedRegion movie (C.cell k).lower (C.cell k).width
        ((activeKeys birth k).biUnion fun p => (X p).outgoing.footprint.finsetCells) ∪
      (bornKeys birth k).biUnion (fun p => (X p).outgoing.movieCells)) =
      (Finset.univ.biUnion fun p => (X p).cells).filter (fun u => start ≤ u movie ∧ u movie < finish) := by
  ext u
  constructor
  · intro hu
    obtain ⟨k, hk, hu⟩ := Finset.mem_biUnion.mp hu
    have hk' := Finset.mem_range.mp hk
    rw [← family_cell_readback C birth X hBornStart hCut hArrival k hk'] at hu
    obtain ⟨hu, hl, hh⟩ := Finset.mem_filter.mp hu
    have hb := C.cell_bounds hk'
    exact Finset.mem_filter.mpr ⟨hu, hb.1.trans hl, hh.trans_le hb.2⟩
  · intro hu
    obtain ⟨hu, hl, hh⟩ := Finset.mem_filter.mp hu
    obtain ⟨k, hk, hkl, hkh⟩ := C.exists_cell hl hh
    refine Finset.mem_biUnion.mpr ⟨k, Finset.mem_range.mpr hk, ?_⟩
    rw [← family_cell_readback C birth X hBornStart hCut hArrival k hk]
    exact Finset.mem_filter.mpr ⟨hu, hkl, hkh⟩

end ContinuousRectangleTilings.OnlineParkedLedger
