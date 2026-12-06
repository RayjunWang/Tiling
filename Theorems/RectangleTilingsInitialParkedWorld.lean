import Theorems.RectangleTilingsForwardSuffixGapReadback

/-! A finished cap or cap-adjacent event contributes its actual parked
columns throughout the later outside movie. -/

set_option autoImplicit false
set_option maxHeartbeats 5300000
noncomputable section

namespace ContinuousRectangleTilings.StraightMovieBridge

open ProjectedArray
open scoped Classical

variable {ι : Type} {M : ℕ+} {movie : Fin 4}

theorem initialParkedWorld_stationary (I : Finset ι) (X Y : ι → StraightMovieBridge M movie)
    (handoff finish : ℤ) (base : Finset (Site 3))
    (hDone : ∀ p ∈ I, (X p).arrival + ((X p).arrivalWidth : ℤ) < handoff)
    (hStart : ∀ p ∈ I, (Y p).outgoing.start < handoff)
    (hFinish : ∀ p ∈ I, finish ≤ (Y p).arrival)
    (hInside : ∀ p ∈ I, (Y p).outgoing.footprint.finsetCells ⊆ base)
    (lo : ℤ) (height : ℕ) (hLo : handoff ≤ lo) (hHi : lo + (height : ℤ) ≤ finish) :
    let world := I.biUnion (fun p => (X p).cells ∪ (Y p).cells)
    let lanes := I.biUnion (fun p => (Y p).outgoing.footprint.finsetCells)
    maskedMovieSlice movie (lo - 1) world base = lanes ∧
      world ∩ extrudedRegion movie lo height base = extrudedRegion movie lo height lanes := by
  intro world lanes
  have hLaneInside : lanes ⊆ base := Finset.biUnion_subset.mpr hInside
  have hAt (z : ℤ) (hz : handoff - 1 ≤ z) (hu : z < finish) (x : Site 3) :
      movie.insertNth z x ∈ world ↔ x ∈ lanes := by
    simp only [world, lanes, Finset.mem_biUnion, Finset.mem_union]
    constructor
    · rintro ⟨p, hp, hX | hY⟩
      · have ht := (((X p).movieCells_mem _).mp hX).2.1
        simp only [Fin.insertNth_apply_same] at ht
        have h := hDone p hp
        omega
      · have ht := (((Y p).movieCells_mem _).mp hY).2.2
        simp only [Fin.removeNth_insertNth] at ht
        exact ⟨p, hp, ht⟩
    · rintro ⟨p, hp, hx⟩
      refine ⟨p, hp, Or.inr (((Y p).movieCells_mem _).mpr ?_)⟩
      simp only [Fin.insertNth_apply_same, Fin.removeNth_insertNth]
      have hW := Int.natCast_nonneg (Y p).arrivalWidth
      have hl := hStart p hp
      have hh := hFinish p hp
      exact ⟨by omega, by omega, hx⟩
  refine ⟨?_, ?_⟩
  · have h := Int.natCast_nonneg height
    ext x
    simp only [maskedMovieSlice, Finset.mem_inter, mem_projectedRegionSlice, hAt (lo - 1) (by omega) (by omega)]
    exact and_iff_left_of_imp (fun hx => hLaneInside hx)
  · ext u
    simp only [Finset.mem_inter, mem_extrudedRegion]
    have hSite (hl : lo ≤ u movie) (hh : u movie < lo + (height : ℤ)) :
        u ∈ world ↔ movie.removeNth u ∈ lanes := by
      simpa only [Fin.insertNth_removeNth, Function.update_eq_self] using
        hAt (u movie) (by omega) (hh.trans_le hHi) (movie.removeNth u)
    constructor
    · rintro ⟨hx, hl, hh, _⟩
      exact ⟨hl, hh, (hSite hl hh).mp hx⟩
    · rintro ⟨hl, hh, hFoot⟩
      exact ⟨(hSite hl hh).mpr hFoot, hl, hh, hLaneInside hFoot⟩

end ContinuousRectangleTilings.StraightMovieBridge
