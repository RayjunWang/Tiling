import Theorems.RectangleTilingsUnaryParkingTemporalBounds
import Theorems.RectangleTilingsOnlineParkedInitialReserve

/-! The exact reserve of the online movie is read from the original
and parked bridges. A prior batch contributes its complete stationary
columns, and the current batch contributes its literal local reserve. -/

set_option autoImplicit false
set_option maxHeartbeats 5100000
noncomputable section

namespace ContinuousRectangleTilings.StraightMovieBridge

open scoped Classical

variable {ι : Type} {M : ℕ+} {movie : Fin 4} {start finish : ℤ}

theorem filter_time_empty_before (X : StraightMovieBridge M movie) (lo hi : ℤ)
    (h : hi ≤ X.outgoing.start) :
    X.cells.filter (fun u => lo ≤ u movie ∧ u movie < hi) = ∅ := by
  apply Finset.eq_empty_of_forall_notMem
  intro u hu
  obtain ⟨hx, _, ht⟩ := Finset.mem_filter.mp hu
  exact (not_lt_of_ge (h.trans ((X.movieCells_mem u).mp hx).1)) ht

theorem filter_time_empty_after (X : StraightMovieBridge M movie) (lo hi : ℤ)
    (h : X.arrival + (X.arrivalWidth : ℤ) ≤ lo) :
    X.cells.filter (fun u => lo ≤ u movie ∧ u movie < hi) = ∅ := by
  apply Finset.eq_empty_of_forall_notMem
  intro u hu
  obtain ⟨hx, ht, _⟩ := Finset.mem_filter.mp hu
  exact (not_lt_of_ge (h.trans ht)) ((X.movieCells_mem u).mp hx).2.1

variable (C : LiteralMovieChronology start finish M)

private theorem separated_cells {i j : ℕ} (hij : i < j) (hj : j < C.count) :
    (C.cell i).upper ≤ (C.cell j).lower := by
  rw [C.cell_upper (hij.trans hj), C.cell_lower hj]
  exact C.cut_mono hij hj.le

theorem online_parkedChain_cell_readback
    (I : Finset ι) (born : ι → Fin C.count) (X Y : ι → StraightMovieBridge M movie)
    (hInput : ∀ p ∈ I,
      (C.cell (born p).val).lower ≤ (X p).outgoing.start ∧
      (X p).arrival + ((X p).arrivalWidth : ℤ) ≤ (C.cell (born p).val).upper)
    (hPark : ∀ p ∈ I,
      (C.cell (born p).val).lower ≤ (Y p).outgoing.start ∧
      (Y p).cut ≤ (C.cell (born p).val).upper ∧ finish ≤ (Y p).arrival)
    (k : ℕ) (hk : k < C.count) :
    let W := C.cell k
    let across := fun u : Site 4 => W.lower ≤ u movie ∧ u movie < W.upper
    let prior := I.filter fun p => (born p).val < k
    let current := I.filter fun p => (born p).val = k
    ((I.biUnion fun p => (X p).cells ∪ (Y p).cells).filter across) =
      extrudedRegion movie W.lower W.width (prior.biUnion fun p => (Y p).outgoing.footprint.finsetCells) ∪
        current.biUnion (fun p => ((X p).cells ∪ (Y p).cells).filter across) := by
  intro W across prior current
  have hEnd : W.lower + (W.width : ℤ) = W.upper := by
    have h := W.width_cast
    omega
  have oldRead (p : ι) (hp : p ∈ I) (h : (born p).val < k) :
      ((X p).cells ∪ (Y p).cells).filter across =
        extrudedRegion movie W.lower W.width (Y p).outgoing.footprint.finsetCells := by
    have hSep : (C.cell (born p).val).upper ≤ W.lower := separated_cells C h hk
    have hX := (X p).filter_time_empty_after W.lower W.upper ((hInput p hp).2.trans hSep)
    have hY := (Y p).through_readback W.lower W.width ((hPark p hp).2.1.trans hSep)
      (hEnd.symm ▸ (C.cell_bounds hk).2.trans (hPark p hp).2.2)
    rw [hEnd] at hY
    exact (Finset.filter_union _ _ _).trans (by rw [hX, Finset.empty_union, hY])
  have laterRead (p : ι) (hp : p ∈ I) (h : k < (born p).val) :
      ((X p).cells ∪ (Y p).cells).filter across = ∅ := by
    have hSep : W.upper ≤ (C.cell (born p).val).lower :=
      separated_cells C h (born p).isLt
    have hX := (X p).filter_time_empty_before W.lower W.upper (hSep.trans (hInput p hp).1)
    have hY := (Y p).filter_time_empty_before W.lower W.upper (hSep.trans (hPark p hp).1)
    exact (Finset.filter_union _ _ _).trans (by rw [hX, hY, Finset.empty_union])
  rw [Finset.filter_biUnion, extrudedRegion_biUnion]
  ext u
  simp only [Finset.mem_union, Finset.mem_biUnion, prior, current, Finset.mem_filter]
  constructor
  · rintro ⟨p, hp, hCell, hAcross⟩
    have hAll : u ∈ ((X p).cells ∪ (Y p).cells).filter across :=
      Finset.mem_filter.mpr ⟨Finset.mem_union.mpr hCell, hAcross⟩
    rcases lt_trichotomy (born p).val k with h | h | h
    · rw [oldRead p hp h] at hAll
      exact Or.inl ⟨p, ⟨hp, h⟩, hAll⟩
    · exact Or.inr ⟨p, ⟨hp, h⟩, ⟨hCell, hAcross⟩⟩
    · rw [laterRead p hp h] at hAll
      exact (Finset.notMem_empty u hAll).elim
  · rintro (⟨p, ⟨hp, h⟩, hu⟩ | ⟨p, ⟨hp, _⟩, hu, htime⟩)
    · have hAll : u ∈ ((X p).cells ∪ (Y p).cells).filter across := by
        rw [oldRead p hp h]
        exact hu
      obtain ⟨hCell, htime⟩ := Finset.mem_filter.mp hAll
      exact ⟨p, hp, Finset.mem_union.mp hCell, htime⟩
    · exact ⟨p, hp, hu, htime⟩

end ContinuousRectangleTilings.StraightMovieBridge
