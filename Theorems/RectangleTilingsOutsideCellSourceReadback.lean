import Theorems.RectangleTilingsOutsideCellParkingMask
import Theorems.RectangleTilingsOutsideCellEmissionEdge
import Theorems.RectangleTilingsEventRecodingProjectedCharge

/-! Read the birth and emitter from the very connectors that enter the
causal batch. The protected run sources in already reserved wrapper cells
and the exterior sources occur exactly once in the projected charge. -/

set_option autoImplicit false
set_option maxHeartbeats 6300000
noncomputable section

namespace ContinuousRectangleTilings.ProjectedArray.LiteralMoviePorts.OrientedUnaryParkingPlan

open OutsideCellBatch
open scoped Classical

variable {κ : Type} {P : Finset (Box 4)} {M : ℕ+} {movie : Fin 4}
  {face : ℤ} {upper countBound : ℕ} {forward : Bool} {U : Finset (Site 4)}
  {T : LiteralMoviePorts M movie face upper countBound forward U}
  {A : HalfOpenLatticeBox 3} {J : Finset κ} {obstacle : κ → HalfOpenLatticeBox 3}
  {W : EventInterval} {arrival : ℤ} {gap margin minWidth slotNeed : ℕ}
  (Q : OrientedUnaryParkingPlan (P := P) T A J obstacle W arrival gap margin minWidth slotNeed)
  {lo hi : ℤ} {C : LiteralMovieChronology lo hi M} (k : Fin C.count)
  (hSource : ∀ p, (C.cell k.val).lower ≤ (T.orientedParkingClip p).start)
  (hStart : (C.cell k.val).lower ≤ W.lower) (hEnd : W.upper ≤ (C.cell k.val).upper)
  (hArrival : hi ≤ arrival)

variable (external : Finset (Fin T.count))

theorem cellWorld_birthMask (physical : Finset (Site 4)) (prior : Finset (Site 3))
    (V : EventInterval) (hTime : (C.cell k.val).lower ≤ V.lower ∧ V.upper = W.lower)
    (hPrior : prior ⊆ A.finsetCells)
    (hSourcesInside : ∀ p ∈ external, (T.orientedParkingClip p).movieCells ⊆
      extrudedRegion movie V.lower V.width A.finsetCells)
    (hWrapped : ∀ p : Fin T.count, p ∉ external →
      (Q.steps.X ⟨p, Finset.mem_univ _⟩).cells ∩ extrudedRegion movie V.lower V.width A.finsetCells ⊆ physical) :
    let batch := Q.toOutsideCellBatch k hSource hStart hEnd hArrival
    let slab := extrudedRegion movie V.lower V.width A.finsetCells
    cellWorld physical prior batch ∩ slab =
      ((physical ∩ slab) ∪ extrudedRegion movie V.lower V.width prior) ∪
        external.biUnion (fun p => (T.orientedParkingClip p).movieCells) := by
  intro batch slab
  have hW := W.ordered
  have hV := V.width_cast
  rw [cellWorld_subband_mask physical prior batch V ⟨hTime.1, hTime.2.le.trans (hW.trans hEnd)⟩ hPrior]
  have hY (p : Fin T.count) (u : Site 4) (hu : u ∈ slab) : u ∉ (batch.parked p).cells := by
    intro hy
    have ht := ((batch.parked p).movieCells_mem u).mp hy
    have hPark := (Q.steps.temporal_bounds ⟨p, Finset.mem_univ _⟩).2.2
    change W.lower ≤ (batch.parked p).outgoing.start at hPark
    have hU := ((mem_extrudedRegion _ _ _ _ _).mp hu).2.1
    have he := hTime.2
    omega
  have hX (p : Fin T.count) (u : Site 4) (hu : u ∈ slab) :
      u ∈ (batch.original p).cells ↔ u ∈ (T.orientedParkingClip p).movieCells := by
    rw [(batch.original p).movieCells_mem, PeriodicMovieClip.movieCells, mem_extrudedRegion,
      Q.toOutsideCellBatch_source k hSource hStart hEnd hArrival]
    have hBefore := ((mem_extrudedRegion _ _ _ _ _).mp hu).2.1
    have hCut := Q.source_end p
    have hLater := (batch.original p).ordered
    change (batch.original p).cut ≤ (batch.original p).arrival at hLater
    have hExact : (batch.original p).cut = W.lower := by
      rw [StraightMovieBridge.cut, Q.toOutsideCellBatch_source k hSource hStart hEnd hArrival]
      exact hCut
    have hAt : u movie < W.lower := by have he := hTime.2; omega
    have hStop : u movie < (batch.original p).arrival + ((batch.original p).arrivalWidth : ℤ) := by
      have hWidth := Int.natCast_nonneg (batch.original p).arrivalWidth
      omega
    rw [hCut]
    simp only [hAt, hStop, true_and]
  ext u
  simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_biUnion, Finset.mem_univ, true_and]
  constructor
  · rintro ((hp | hp) | ⟨⟨p, hx | hy⟩, hu⟩)
    · exact Or.inl (Or.inl hp)
    · exact Or.inl (Or.inr hp)
    · by_cases he : p ∈ external
      · exact Or.inr ⟨p, he, (hX p u hu).mp hx⟩
      · exact Or.inl (Or.inl ⟨hWrapped p he (Finset.mem_inter.mpr ⟨hx, hu⟩), hu⟩)
    · exact False.elim (hY p u hu hy)
  · rintro ((hp | hp) | ⟨p, he, hp⟩)
    · exact Or.inl (Or.inl hp)
    · exact Or.inl (Or.inr hp)
    · have hu := hSourcesInside p he hp
      exact Or.inr ⟨⟨p, Or.inl ((hX p u hu).mpr hp)⟩, hu⟩

theorem cellWorld_emissionMask (physical : Finset (Site 4)) (prior native released : Finset (Site 3))
    (hPrior : prior ⊆ A.finsetCells)
    (hEdge : (C.cell k.val).lower ≤ W.lower - 1)
    (hPositive : ∀ p, 0 < (T.orientedParkingClip p).width)
    (hInside : ∀ p, (T.orientedParkingClip p).footprint.finsetCells ⊆ A.finsetCells)
    (hReleased : ∀ p : Fin T.count, p ∉ external → (T.orientedParkingClip p).footprint.finsetCells ⊆ released)
    (hReleaseRead : maskedMovieSlice movie (W.lower - 1) physical A.finsetCells = native ∪ released) :
    let batch := Q.toOutsideCellBatch k hSource hStart hEnd hArrival
    maskedMovieSlice movie (W.lower - 1) (cellWorld physical prior batch) A.finsetCells =
      (native ∪ prior) ∪ (released ∪ external.biUnion (fun p => (T.orientedParkingClip p).footprint.finsetCells)) := by
  intro batch
  have hx (p : Fin T.count) : (batch.original p).outgoing.start < W.lower ∧ W.lower ≤ (batch.original p).arrival := by
    have hCut : (batch.original p).cut = W.lower := by
      rw [StraightMovieBridge.cut, Q.toOutsideCellBatch_source k hSource hStart hEnd hArrival]
      exact Q.source_end p
    refine ⟨?_, hCut ▸ (batch.original p).ordered⟩
    rw [Q.toOutsideCellBatch_source k hSource hStart hEnd hArrival]
    have he := Q.source_end p
    have hp := Int.natCast_pos.mpr (hPositive p)
    omega
  have hy (p : Fin T.count) : W.lower ≤ (batch.parked p).outgoing.start :=
    (Q.steps.temporal_bounds ⟨p, Finset.mem_univ _⟩).2.2
  have hInside' (p : Fin T.count) : (batch.original p).outgoing.footprint.finsetCells ⊆ A.finsetCells := by
    rw [Q.toOutsideCellBatch_source k hSource hStart hEnd hArrival]
    exact hInside p
  rw [cellWorld_emission_edge physical prior batch W.lower hPrior ⟨hEdge, W.ordered.trans hEnd⟩ hx hy hInside', hReleaseRead]
  have he (p : Fin T.count) : (batch.original p).outgoing = T.orientedParkingClip p :=
    Q.toOutsideCellBatch_source k hSource hStart hEnd hArrival p
  ext u
  simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and, he]
  constructor
  · rintro ((hn | hr) | hp | ⟨p, hs⟩)
    · exact Or.inl (Or.inl hn)
    · exact Or.inr (Or.inl hr)
    · exact Or.inl (Or.inr hp)
    · by_cases hc : p ∈ external
      · exact Or.inr (Or.inr ⟨p, hc, hs⟩)
      · exact Or.inr (Or.inl (hReleased p hc hs))
  · rintro ((hn | hp) | hr | ⟨p, _, hs⟩)
    · exact Or.inl (Or.inl hn)
    · exact Or.inr (Or.inl hp)
    · exact Or.inl (Or.inr hr)
    · exact Or.inr (Or.inr ⟨p, hs⟩)

end ContinuousRectangleTilings.ProjectedArray.LiteralMoviePorts.OrientedUnaryParkingPlan
