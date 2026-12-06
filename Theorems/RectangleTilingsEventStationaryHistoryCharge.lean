import Theorems.RectangleTilingsStationaryArrayHold
import Theorems.RectangleTilingsPeriodicMovieClip
import Theorems.RectangleTilingsStartingCollarFamilyCharge
import Theorems.RectangleTilingsStationaryEnclosureAnnuli

/-! Earlier actual outputs can be held in the projected event exterior without changing its charge. -/
set_option autoImplicit false
set_option maxHeartbeats 3500000
noncomputable section

namespace ContinuousRectangleTilings

open ProjectedArray

/-- A stored boundary retains the union of the actual tiled array
footprints. The heights have no effect on this projected tiling. -/
theorem ProjectedArray.ArrayBoundary.footprintSupport_positive
    {P : Finset (Box 4)} {movie : Fin 4} {scale : ℕ} (A : ArrayBoundary P movie scale) :
    FiniteRegionTiling (deleteAxisPalette P movie) A.footprintSupport := by
  unfold ArrayBoundary.footprintSupport
  apply FiniteRegionTiling.biUnion
  · intro p hp q hq hn
    exact A.disjoint hp hq hn
  · intro p _
    exact arrayFootprint_positive movie (A.atom p) scale

/-- The literal stationary footprint of each parked clip is neutral
in the movie-deleted palette by its inherited nonmovie period. -/
theorem PeriodicMovieClip.footprint_projectedCharge_zero
    {P : Finset (Box 4)} {movie : Fin 4} {M : ℕ+}
    (C : PeriodicMovieClip M movie) (hP : TwoAxisCondition P)
    (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)) :
    finiteRegionCharge (deleteAxisPalette P movie) C.footprint.finsetCells = 0 := by
  have hSides (R : Box 3) (hR : R ∈ deleteAxisPalette P movie) (j : Fin 3) : (R j : ℕ) ∣ (M : ℕ) := by
    obtain ⟨B, hB, rfl⟩ := Finset.mem_image.mp hR
    exact hM B hB (movie.succAbove j)
  exact (hP.deleteAxisPalette movie).latticeBoxCharge_zero_of_one_multiple_side_three M hSides
    C.footprint C.ordered C.normal C.periodic

/-- The next event may preserve its already allocated parked lanes
and live array support. Removing these actual disjoint supports leaves
the same projected neutrality of the available region. -/
theorem eventAvailable_projectedCharge_zero_with_history
    {P : Finset (Box 4)} {movie : Fin 4} {M : ℕ+} {scale : ℕ}
    (hP : TwoAxisCondition P) (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ))
    (stored : ArrayBoundary P movie scale) {κ : Type}
    (I : Finset κ) (clips : κ → PeriodicMovieClip M movie)
    (base excluded : Finset (Site 3))
    (hZero : finiteRegionCharge (deleteAxisPalette P movie) (base \ excluded) = 0)
    (hPair : (I : Set κ).PairwiseDisjoint fun p => (clips p).footprint.finsetCells) :
    let lanes := I.biUnion fun p => (clips p).footprint.finsetCells
    Disjoint stored.footprintSupport lanes →
    stored.footprintSupport ∪ lanes ⊆ base \ excluded →
    finiteRegionCharge (deleteAxisPalette P movie) (base \ (excluded ∪ (stored.footprintSupport ∪ lanes))) = 0 := by
  intro lanes hClear hFit
  let Q := deleteAxisPalette P movie
  have hLane : finiteRegionCharge Q lanes = 0 := by
    change finiteRegionCharge Q (I.biUnion fun p => (clips p).footprint.finsetCells) = 0
    rw [finiteRegionCharge_biUnion_disjoint _ _ _ hPair]
    exact Finset.sum_eq_zero fun p _ => (clips p).footprint_projectedCharge_zero hP hM
  have hAll :
      finiteRegionCharge Q (stored.footprintSupport ∪ lanes) = 0 := by
    rw [finiteRegionCharge_union _ _ _ hClear, stored.footprintSupport_positive.charge_eq_zero, hLane, add_zero]
  have hEq : base \ (excluded ∪ (stored.footprintSupport ∪ lanes)) =
      (base \ excluded) \ (stored.footprintSupport ∪ lanes) := by
    ext x
    simp only [Finset.mem_union, Finset.mem_sdiff]
    tauto
  rw [hEq, finiteRegionCharge_sdiff_of_subset _ _ _ hFit, hZero, hAll, sub_zero]

end ContinuousRectangleTilings
