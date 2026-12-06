import Theorems.RectangleTilingsOnlineParkedTrueCharge
import Theorems.RectangleTilingsStartingCollarFamilyCharge
import Theorems.RectangleTilingsArrayMovieReflection

/-! Every literal time clip of an original straight stream is blocked by
the nonmovie normal period in the array charge. -/
set_option autoImplicit false
set_option maxHeartbeats 5900000
noncomputable section

namespace ContinuousRectangleTilings.StraightMovieBridge

open ProjectedArray
open scoped Classical

variable {P : Finset (Box 4)} {M : ℕ+} {movie : Fin 4}

theorem time_clip_exact (X : StraightMovieBridge M movie) (start finish : ℤ) :
    let lo := max start X.outgoing.start
    let hi := min finish (X.arrival + (X.arrivalWidth : ℤ))
    (X.cells.filter fun u => start ≤ u movie ∧ u movie < finish) =
      extrudedRegion movie lo (hi - lo).toNat X.outgoing.footprint.finsetCells := by
  intro lo hi
  ext u
  simp only [Finset.mem_filter, X.movieCells_mem, mem_extrudedRegion]
  by_cases h : lo ≤ hi
  · rw [Int.toNat_of_nonneg (sub_nonneg.mpr h), add_sub_cancel]
    constructor
    · rintro ⟨⟨hl, hu, hx⟩, hs, hf⟩
      exact ⟨max_le hs hl, lt_min hf hu, hx⟩
    · rintro ⟨hl, hu, hx⟩
      exact ⟨⟨(le_max_right _ _).trans hl, hu.trans_le (min_le_right _ _), hx⟩,
        (le_max_left _ _).trans hl, hu.trans_le (min_le_left _ _)⟩
  · have hCast : ((hi - lo).toNat : ℤ) = 0 := by rw [Int.toNat_of_nonpos (by omega)]; rfl
    rw [hCast, add_zero]
    have hContr : X.outgoing.start ≤ u movie → u movie < X.arrival + (X.arrivalWidth : ℤ) →
        start ≤ u movie → u movie < finish → False := by
      intro hS hE hl hh
      apply h
      exact le_trans (max_le hl hS) (le_min hh.le hE.le)
    exact ⟨fun ⟨⟨hl, hu, _⟩, hs, hf⟩ => (hContr hl hu hs hf).elim,
      fun ⟨hl, hu, _⟩ => (not_lt_of_ge hl hu).elim⟩

theorem mappedCharge_time_clip_zero (X : StraightMovieBridge M movie) (start finish : ℤ) :
    regionChargeToArrayLaurent P M movie (finiteRegionCharge P
      (X.cells.filter fun u => start ≤ u movie ∧ u movie < finish)) = 0 := by
  rw [X.time_clip_exact]
  exact mappedCharge_extruded_periodicSide M movie X.outgoing.footprint X.outgoing.ordered
    X.outgoing.normal X.outgoing.periodic _ _

theorem mappedCharge_reflected_time_clip_zero (X : StraightMovieBridge M movie) (center start finish : ℤ) :
    regionChargeToArrayLaurent P M movie (finiteRegionCharge P
      (reflectRegion movie center (X.cells.filter fun u => start ≤ u movie ∧ u movie < finish))) = 0 := by
  rw [X.time_clip_exact, reflectRegion_movie_extruded]
  exact mappedCharge_extruded_periodicSide M movie X.outgoing.footprint X.outgoing.ordered
    X.outgoing.normal X.outgoing.periodic _ _

/-- A cut by the true movie slab is phase-neutral in the projected
array charge. This includes arbitrarily short clips at an event seam. -/
theorem mappedCharge_biUnion_time_clip_zero {ι : Type} (I : Finset ι)
    (X : ι → StraightMovieBridge M movie) (start finish : ℤ)
    (hPair : (I : Set ι).PairwiseDisjoint (fun p => (X p).cells)) :
    regionChargeToArrayLaurent P M movie (finiteRegionCharge P
      ((I.biUnion fun p => (X p).cells).filter fun u => start ≤ u movie ∧ u movie < finish)) = 0 := by
  let clip (p : ι) := (X p).cells.filter fun u => start ≤ u movie ∧ u movie < finish
  have hRead : ((I.biUnion fun p => (X p).cells).filter fun u => start ≤ u movie ∧ u movie < finish) =
      I.biUnion clip := by
    ext u
    simp only [Finset.mem_filter, Finset.mem_biUnion, clip]
    aesop
  rw [hRead, finiteRegionCharge_biUnion_disjoint _ _ _ (fun p hp q hq hn => (hPair hp hq hn).mono
    (Finset.filter_subset _ _) (Finset.filter_subset _ _)), map_sum]
  exact Finset.sum_eq_zero (fun p _ => (X p).mappedCharge_time_clip_zero start finish)

end ContinuousRectangleTilings.StraightMovieBridge
