import Theorems.RectangleTilingsStraightMovieBridge

/-! Exact footprints inside the slabs traversed by a positive movie bridge. -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
noncomputable section

namespace ContinuousRectangleTilings.StraightMovieBridge

variable {M : ℕ+} {movie : Fin 4}

theorem movieCells_mem (X : StraightMovieBridge M movie) (u : Site 4) :
    u ∈ X.cells ↔ X.outgoing.start ≤ u movie ∧
      u movie < X.arrival + (X.arrivalWidth : ℤ) ∧ movie.removeNth u ∈ X.outgoing.footprint.finsetCells := by
  rw [X.exactCells, mem_extrudedRegion]
  have hEnd : X.outgoing.start + ((X.outgoing.width + X.gap + X.arrivalWidth : ℕ) : ℤ) =
      X.arrival + (X.arrivalWidth : ℤ) := by
    push_cast
    rw [X.gap_cast]
    unfold cut
    ring
  rw [hEnd]

/-- Every fully traversed stage sees the exact same stationary footprint. -/
theorem through_readback (X : StraightMovieBridge M movie) (start : ℤ) (height : ℕ)
    (hLo : X.cut ≤ start) (hHi : start + (height : ℤ) ≤ X.arrival) :
    X.cells.filter (fun u => start ≤ u movie ∧ u movie < start + (height : ℤ)) =
      extrudedRegion movie start height X.outgoing.footprint.finsetCells := by
  ext u
  simp only [Finset.mem_filter, X.movieCells_mem, mem_extrudedRegion]
  constructor
  · rintro ⟨⟨_, _, hSpace⟩, hlo, hhi⟩
    exact ⟨hlo, hhi, hSpace⟩
  · rintro ⟨hlo, hhi, hSpace⟩
    refine ⟨⟨?_, ?_, hSpace⟩, hlo, hhi⟩
    · unfold cut at hLo
      omega
    · omega

/-- The arrival slab sees the actual protected incoming port alone. -/
theorem arrival_readback (X : StraightMovieBridge M movie) (height : ℕ)
    (hHeight : X.arrivalWidth ≤ height) :
    X.cells.filter (fun u => X.arrival ≤ u movie ∧ u movie < X.arrival + (height : ℤ)) =
      X.incoming.movieCells := by
  ext u
  simp only [Finset.mem_filter, X.movieCells_mem, incoming, PeriodicMovieClip.movieCells,
    PeriodicMovieClip.atFace, mem_extrudedRegion]
  constructor
  · rintro ⟨⟨_, hh, hs⟩, hl, _⟩
    exact ⟨hl, hh, hs⟩
  · rintro ⟨hl, hh, hs⟩
    have hBefore := X.ordered
    exact ⟨⟨by omega, hh, hs⟩, hl, by omega⟩

/-- The sending slab sees the actual protected outgoing port alone. -/
theorem departure_readback (X : StraightMovieBridge M movie) (lo : ℤ) (hLo : lo ≤ X.outgoing.start) :
    X.cells.filter (fun u => lo ≤ u movie ∧ u movie < X.cut) = X.outgoing.movieCells := by
  ext u
  simp only [Finset.mem_filter, X.movieCells_mem, PeriodicMovieClip.movieCells, mem_extrudedRegion]
  constructor
  · rintro ⟨⟨hl, _, hs⟩, _, hh⟩
    exact ⟨hl, hh, hs⟩
  · rintro ⟨hl, hh, hs⟩
    have hBefore := X.ordered
    refine ⟨⟨hl, by omega, hs⟩, hLo.trans hl, hh⟩

theorem disjoint_of_time_ordered (X Y : StraightMovieBridge M movie)
    (hOrdered : X.arrival + (X.arrivalWidth : ℤ) ≤ Y.outgoing.start) :
    Disjoint X.cells Y.cells := by
  apply Finset.disjoint_left.mpr
  intro u hu hv
  have h1 := (X.movieCells_mem u).mp hu
  have h2 := (Y.movieCells_mem u).mp hv
  omega

/-- Parallel straight spans can share a lane only at disjoint times.
Their positive fillings then compose on the exact reserved union. -/
theorem exists_uniform_positive_family {P : Finset (Box 4)} (hP : TwoAxisCondition P)
    (movie : Fin 4) :
    ∃ minimum : ℕ, 0 < minimum ∧
      ∀ (M : ℕ+) (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ))
        {ι : Type*} (I : Finset ι) (X : ι → StraightMovieBridge M movie),
      (∀ p ∈ I, ∀ j ≠ (X p).outgoing.normal,
        (minimum : ℤ) ≤ (X p).outgoing.footprint.upper j - (X p).outgoing.footprint.lower j) →
      ((I : Set ι).Pairwise fun p q =>
        Disjoint (X p).outgoing.footprint.finsetCells (X q).outgoing.footprint.finsetCells ∨
        (X p).arrival + ((X p).arrivalWidth : ℤ) ≤ (X q).outgoing.start ∨
        (X q).arrival + ((X q).arrivalWidth : ℤ) ≤ (X p).outgoing.start) →
      FiniteRegionTiling P (I.biUnion fun p => (X p).cells) := by
  obtain ⟨minimum, hMin, fill⟩ := exists_uniform_positive hP movie
  refine ⟨minimum, hMin, ?_⟩
  intro M hM ι I X hWide hApart
  apply FiniteRegionTiling.biUnion
  · intro p hp q hq hpq
    rcases hApart hp hq hpq with h | h | h
    · exact (X p).disjoint_of_lane_disjoint (X q) h
    · exact (X p).disjoint_of_time_ordered (X q) h
    · exact ((X q).disjoint_of_time_ordered (X p) h).symm
  · exact fun p hp => fill M hM (X p) (hWide p hp)

end ContinuousRectangleTilings.StraightMovieBridge
