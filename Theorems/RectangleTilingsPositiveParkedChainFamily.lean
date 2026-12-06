import Theorems.RectangleTilingsUnaryParkedCollectorArrivals

/-! Original source connectors occupy their event and parking window.
Parked connectors continue until their own collector slot. Window
order and the actual old-lane protection give disjoint positive
restoration of all the connectors on one side of the collector. -/

set_option autoImplicit false
set_option maxHeartbeats 3900000
noncomputable section

namespace ContinuousRectangleTilings.StraightMovieBridge

open scoped Classical

variable {ι β : Type} {P : Finset (Box 4)} {M : ℕ+} {movie : Fin 4}

theorem disjoint_of_ordered_times (X Y : StraightMovieBridge M movie)
    (hTime : X.arrival + (X.arrivalWidth : ℤ) ≤ Y.outgoing.start) :
    Disjoint X.cells Y.cells := by
  apply Finset.disjoint_left.mpr
  intro u hX hY
  have hx := (X.movieCells_mem u).mp hX
  have hy := (Y.movieCells_mem u).mp hY
  exact (not_lt_of_ge (hTime.trans hy.1)) hx.2.1

theorem positive_parked_chain_family
    (I : Finset ι) (batch : ι → β) (window : β → EventInterval)
    (X Y : ι → StraightMovieBridge M movie)
    (hWindow : ∀ p ∈ I, ∀ q ∈ I, batch p ≠ batch q →
      (window (batch p)).upper ≤ (window (batch q)).lower ∨
        (window (batch q)).upper ≤ (window (batch p)).lower)
    (hInput : ∀ p ∈ I, (window (batch p)).lower ≤ (X p).outgoing.start ∧
      (X p).arrival + ((X p).arrivalWidth : ℤ) ≤ (window (batch p)).upper)
    (hParkStart : ∀ p ∈ I, (window (batch p)).lower ≤ (Y p).outgoing.start)
    (hSame : ∀ p ∈ I, ∀ q ∈ I, p ≠ q → batch p = batch q →
      Disjoint (X p).outgoing.footprint.finsetCells (X q).outgoing.footprint.finsetCells)
    (hPark : (I : Set ι).PairwiseDisjoint fun p => (Y p).outgoing.footprint.finsetCells)
    (hPast : ∀ p ∈ I, ∀ q ∈ I, (window (batch q)).upper ≤ (window (batch p)).lower →
      Disjoint (X p).outgoing.footprint.finsetCells (Y q).outgoing.footprint.finsetCells)
    (hBatch : ∀ p ∈ I, ∀ q ∈ I, batch p = batch q →
      Disjoint (X p).outgoing.footprint.finsetCells (Y q).outgoing.footprint.finsetCells)
    (hX : ∀ p ∈ I, FiniteRegionTiling P (X p).cells)
    (hY : ∀ p ∈ I, FiniteRegionTiling P (Y p).cells) :
    Disjoint (I.biUnion fun p => (X p).cells) (I.biUnion fun p => (Y p).cells) ∧
    FiniteRegionTiling P ((I.biUnion fun p => (X p).cells) ∪ (I.biUnion fun p => (Y p).cells)) := by
  have xPair : (I : Set ι).PairwiseDisjoint fun p => (X p).cells := by
    intro p hp q hq hne
    by_cases he : batch p = batch q
    · exact (X p).disjoint_of_lane_disjoint (X q) (hSame p hp q hq hne he)
    · rcases hWindow p hp q hq he with h | h
      · exact (X p).disjoint_of_ordered_times (X q) ((hInput p hp).2.trans (h.trans (hInput q hq).1))
      · exact ((X q).disjoint_of_ordered_times (X p) ((hInput q hq).2.trans (h.trans (hInput p hp).1))).symm
  have yPair : (I : Set ι).PairwiseDisjoint fun p => (Y p).cells :=
    fun p hp q hq hne => (Y p).disjoint_of_lane_disjoint (Y q) (hPark hp hq hne)
  have together : Disjoint (I.biUnion fun p => (X p).cells) (I.biUnion fun p => (Y p).cells) := by
    apply Finset.disjoint_left.mpr
    intro u hu hv
    obtain ⟨p, hp, hu⟩ := Finset.mem_biUnion.mp hu
    obtain ⟨q, hq, hv⟩ := Finset.mem_biUnion.mp hv
    have hpq : Disjoint (X p).cells (Y q).cells := by
      by_cases he : batch p = batch q
      · exact (X p).disjoint_of_lane_disjoint (Y q) (hBatch p hp q hq he)
      · rcases hWindow p hp q hq he with h | h
        · exact (X p).disjoint_of_ordered_times (Y q) ((hInput p hp).2.trans (h.trans (hParkStart q hq)))
        · exact (X p).disjoint_of_lane_disjoint (Y q) (hPast p hp q hq h)
    exact Finset.disjoint_left.mp hpq hu hv
  exact ⟨together, (FiniteRegionTiling.biUnion I _ xPair hX).union
    (FiniteRegionTiling.biUnion I _ yPair hY) together⟩

end ContinuousRectangleTilings.StraightMovieBridge
