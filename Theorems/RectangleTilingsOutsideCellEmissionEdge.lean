import Theorems.RectangleTilingsCausalOutsideConstruction

/-! At the emitted face, original input lanes are still present and
their parked destinations have not yet entered the movie. -/

set_option autoImplicit false
set_option maxHeartbeats 4400000
noncomputable section

namespace ContinuousRectangleTilings.ProjectedArray.OutsideCellBatch

open scoped Classical

variable {M : ℕ+} {movie : Fin 4} {start finish : ℤ}
  {C : LiteralMovieChronology start finish M} {base : Finset (Site 3)}

theorem cellWorld_emission_edge (physical : Finset (Site 4)) (prior : Finset (Site 3))
    {k : Fin C.count} (B : OutsideCellBatch C movie base k) (edge : ℤ)
    (hPrior : prior ⊆ base)
    (hEdge : (C.cell k.val).lower ≤ edge - 1 ∧ edge ≤ (C.cell k.val).upper)
    (hX : ∀ p, (B.original p).outgoing.start < edge ∧ edge ≤ (B.original p).arrival)
    (hY : ∀ p, edge ≤ (B.parked p).outgoing.start)
    (hInside : ∀ p, (B.original p).outgoing.footprint.finsetCells ⊆ base) :
    maskedMovieSlice movie (edge - 1) (cellWorld physical prior B) base =
      maskedMovieSlice movie (edge - 1) physical base ∪
        (prior ∪ (Finset.univ.biUnion fun p => (B.original p).outgoing.footprint.finsetCells)) := by
  let V := C.cell k.val
  let z := edge - 1
  let sources := Finset.univ.biUnion (fun p => (B.original p).outgoing.footprint.finsetCells)
  let rays := Finset.univ.biUnion (fun p => (B.original p).cells ∪ (B.parked p).cells)
  let old := extrudedRegion movie V.lower V.width prior
  have hClock : V.lower + (V.width : ℤ) = V.upper := by have h := V.width_cast; omega
  have hTime : V.lower ≤ z ∧ z < V.lower + (V.width : ℤ) := by
    rw [hClock]
    refine ⟨hEdge.1, ?_⟩
    change edge - 1 < (C.cell k.val).upper
    have h := hEdge.2
    omega
  have hOld : projectedRegionSlice movie z old = prior := by
    ext x
    exact (mem_projectedRegionSlice_extrudedRegion movie V.lower z V.width prior x).trans (and_iff_right hTime)
  have hRays : projectedRegionSlice movie z rays = sources := by
    ext x
    simp only [mem_projectedRegionSlice, rays, sources, Finset.mem_biUnion, Finset.mem_univ, true_and,
      Finset.mem_union]
    constructor
    · rintro ⟨p, hx | hy⟩
      · have hh := (((B.original p).movieCells_mem _).mp hx).2.2
        simp only [Fin.removeNth_insertNth] at hh
        exact ⟨p, hh⟩
      · have hh := (((B.parked p).movieCells_mem _).mp hy).1
        simp only [Fin.insertNth_apply_same] at hh
        have hs := hY p
        dsimp only [z] at hh
        omega
    · rintro ⟨p, hx⟩
      refine ⟨p, Or.inl (((B.original p).movieCells_mem _).mpr ?_)⟩
      simp only [Fin.insertNth_apply_same, Fin.removeNth_insertNth]
      have hh := hX p
      have hw := Int.natCast_nonneg (B.original p).arrivalWidth
      dsimp only [z]
      exact ⟨by omega, by omega, hx⟩
  have hUnion : projectedRegionSlice movie z (cellWorld physical prior B) =
      projectedRegionSlice movie z physical ∪
        (projectedRegionSlice movie z old ∪ projectedRegionSlice movie z rays) := by
    ext x
    simp only [cellWorld, old, V, rays, mem_projectedRegionSlice, Finset.mem_union]
  have hSourcesInside : sources ⊆ base := Finset.biUnion_subset.mpr (fun p _ => hInside p)
  change maskedMovieSlice movie z (cellWorld physical prior B) base =
    maskedMovieSlice movie z physical base ∪ (prior ∪ sources)
  unfold maskedMovieSlice
  rw [hUnion, hOld, hRays, Finset.union_inter_distrib_right,
    Finset.inter_eq_left.mpr (Finset.union_subset hPrior hSourcesInside)]

end ContinuousRectangleTilings.ProjectedArray.OutsideCellBatch
