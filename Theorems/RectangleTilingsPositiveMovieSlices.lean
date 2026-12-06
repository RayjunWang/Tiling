import Theorems.RectangleTilingsProjectedSliceBalance
import Theorems.RectangleTilingsAxisBands

/-! An actual finite positive tiling restricts to each literal lattice slice. -/
set_option autoImplicit false
set_option maxHeartbeats 4000000
noncomputable section

namespace ContinuousRectangleTilings

def AnchoredBox.movieFootprint {P : Finset (Box 4)} (t : AnchoredBox P) (movie : Fin 4) :
    AnchoredBox (deleteAxisPalette P movie) :=
  ⟨⟨deleteAxisBox movie t.tile.val, Finset.mem_image.mpr ⟨t.tile.val, t.tile.property, rfl⟩⟩,
    movie.removeNth t.anchor⟩

theorem AnchoredBox.mem_movieFootprint_iff {P : Finset (Box 4)} (t : AnchoredBox P)
    (movie : Fin 4) (z : ℤ) (x : Site 3) :
    (movie.insertNth z x : Site 4) ∈ t.finsetCells ↔
      (t.anchor movie ≤ z ∧ z < t.anchor movie + (t.tile.val movie : ℤ)) ∧
        x ∈ (t.movieFootprint movie).finsetCells := by
  rw [t.mem_finsetCells_iff, (t.movieFootprint movie).mem_finsetCells_iff, t.mem_cells_iff_bounds,
    (t.movieFootprint movie).mem_cells_iff_bounds]
  constructor
  · intro h
    refine ⟨by simpa only [Fin.insertNth_apply_same] using h movie, ?_⟩
    intro j
    simpa only [AnchoredBox.movieFootprint, Fin.removeNth, Fin.insertNth_apply_succAbove, deleteAxisBox] using
      h (movie.succAbove j)
  · rintro ⟨ht, hx⟩ j
    obtain rfl | ⟨k, rfl⟩ := Fin.eq_self_or_eq_succAbove movie j
    · simpa only [Fin.insertNth_apply_same] using ht
    · simpa only [AnchoredBox.movieFootprint, Fin.removeNth, Fin.insertNth_apply_succAbove, deleteAxisBox] using hx k

/-- Project the actual tiles which meet the given lattice slice.
Their projected supports remain pairwise disjoint and cover exactly. -/
theorem FiniteRegionTiling.movieSlice {P : Finset (Box 4)} {U : Finset (Site 4)}
    (hU : FiniteRegionTiling P U) (movie : Fin 4) (z : ℤ) :
    FiniteRegionTiling (deleteAxisPalette P movie) (projectedRegionSlice movie z U) := by
  classical
  obtain ⟨T, hT, rfl⟩ := hU
  let active := T.filter fun t => t.anchor movie ≤ z ∧ z < t.anchor movie + (t.tile.val movie : ℤ)
  let trace := active.image (fun t => t.movieFootprint movie)
  refine ⟨trace, ?_, ?_⟩
  · intro r hr s hs hn
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hr
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hs
    obtain ⟨hpT, hpZ⟩ := Finset.mem_filter.mp hp
    obtain ⟨hqT, hqZ⟩ := Finset.mem_filter.mp hq
    have hne : p ≠ q := fun e => hn (congrArg (fun t => AnchoredBox.movieFootprint t movie) e)
    apply Finset.disjoint_left.mpr
    intro x hx hy
    exact Finset.disjoint_left.mp (hT hpT hqT hne) ((p.mem_movieFootprint_iff movie z x).mpr ⟨hpZ, hx⟩)
      ((q.mem_movieFootprint_iff movie z x).mpr ⟨hqZ, hy⟩)
  · ext x
    simp only [trace, active, Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter, mem_projectedRegionSlice]
    constructor
    · rintro ⟨r, ⟨p, ⟨hp, hZ⟩, rfl⟩, hx⟩
      exact ⟨p, hp, (p.mem_movieFootprint_iff movie z x).mpr ⟨hZ, hx⟩⟩
    · rintro ⟨p, hp, hx⟩
      obtain ⟨hZ, hx⟩ := (p.mem_movieFootprint_iff movie z x).mp hx
      exact ⟨p.movieFootprint movie, ⟨p, ⟨hp, hZ⟩, rfl⟩, hx⟩

end ContinuousRectangleTilings
