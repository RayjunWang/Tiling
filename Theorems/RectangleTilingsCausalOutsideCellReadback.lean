import Theorems.RectangleTilingsOnlineParkedChainReadback
import Theorems.RectangleTilingsFiniteForwardSuffix

/-! Chronological assembly of literal batches chosen during construction.
Previous batches occupy only their parked columns and later batches do
not enter the present slab. -/

set_option autoImplicit false
set_option maxHeartbeats 6500000
noncomputable section

namespace ContinuousRectangleTilings.ProjectedArray

open scoped Classical BigOperators

variable {M : ℕ+} {movie : Fin 4} {start finish : ℤ}
  (C : LiteralMovieChronology start finish M)

structure OutsideCellBatch (movie : Fin 4) (base : Finset (Site 3)) (k : Fin C.count) where
  count : ℕ
  original : Fin count → StraightMovieBridge M movie
  parked : Fin count → StraightMovieBridge M movie
  original_start : ∀ p, (C.cell k.val).lower ≤ (original p).outgoing.start
  original_end : ∀ p, (original p).arrival + ((original p).arrivalWidth : ℤ) ≤ (C.cell k.val).upper
  parked_start : ∀ p, (C.cell k.val).lower ≤ (parked p).outgoing.start
  parked_cut : ∀ p, (parked p).cut ≤ (C.cell k.val).upper
  parked_end : ∀ p, finish ≤ (parked p).arrival
  parked_inside : ∀ p, (parked p).outgoing.footprint.finsetCells ⊆ base

namespace OutsideCellBatch

variable {C} {base : Finset (Site 3)}

def empty (k : Fin C.count) : OutsideCellBatch C movie base k where
  count := 0
  original := Fin.elim0
  parked := Fin.elim0
  original_start p := Fin.elim0 p
  original_end p := Fin.elim0 p
  parked_start p := Fin.elim0 p
  parked_cut p := Fin.elim0 p
  parked_end p := Fin.elim0 p
  parked_inside p := Fin.elim0 p

variable (D : ∀ k : Fin C.count, OutsideCellBatch C movie base k)

abbrev Key := Σ k : Fin C.count, Fin (D k).count

def originalAt (p : Key D) : StraightMovieBridge M movie := (D p.1).original p.2

def parkedAt (p : Key D) : StraightMovieBridge M movie := (D p.1).parked p.2

def fullWorld (physical : Finset (Site 4)) : Finset (Site 4) :=
  physical ∪ Finset.univ.biUnion (fun p : Key D => (originalAt D p).cells ∪ (parkedAt D p).cells)

def parkedFootprint {k : Fin C.count} (batch : OutsideCellBatch C movie base k) : Finset (Site 3) :=
  Finset.univ.biUnion (fun p => (batch.parked p).outgoing.footprint.finsetCells)

def priorFootprint (k : ℕ) : Finset (Site 3) :=
  ((Finset.univ : Finset (Fin C.count)).filter (fun p => p.val < k)).biUnion
    (fun p => parkedFootprint (D p))

theorem priorFootprint_keys (k : ℕ) :
    priorFootprint D k =
      ((Finset.univ : Finset (Key D)).filter (fun p => p.1.val < k)).biUnion
        (fun p => (parkedAt D p).outgoing.footprint.finsetCells) := by
  classical
  ext u
  simp only [priorFootprint, parkedFootprint, parkedAt, Finset.mem_biUnion, Finset.mem_filter,
    Finset.mem_univ, true_and]
  constructor
  · rintro ⟨j, hj, p, hp⟩
    exact ⟨⟨j, p⟩, hj, hp⟩
  · rintro ⟨⟨j, p⟩, hj, hp⟩
    exact ⟨j, hj, p, hp⟩

theorem priorFootprint_congr {E : ∀ k : Fin C.count, OutsideCellBatch C movie base k}
    (k : ℕ) (h : ∀ j : Fin C.count, j.val < k → D j = E j) :
    priorFootprint D k = priorFootprint E k := by
  unfold priorFootprint
  exact Finset.biUnion_congr rfl (fun j hj => congrArg parkedFootprint (h j (Finset.mem_filter.mp hj).2))

def bornRegion (k : ℕ) : Finset (Site 4) :=
  ((Finset.univ : Finset (Key D)).filter (fun p => p.1.val = k)).biUnion
    (fun p => (originalAt D p).cells ∪ (parkedAt D p).cells)

def slit (k : ℕ) : Finset (Site 4) :=
  extrudedRegion movie (C.cell k).lower (C.cell k).width base

def localWorld (physical : Finset (Site 4)) (k : ℕ) : Finset (Site 4) :=
  physical ∪ (extrudedRegion movie (C.cell k).lower (C.cell k).width (priorFootprint D k) ∪ bornRegion D k)

theorem fullWorld_cell (physical : Finset (Site 4)) (k : ℕ) (hk : k < C.count) :
    fullWorld D physical ∩ slit (base := base) (C := C) (movie := movie) k =
      localWorld D physical k ∩ slit (base := base) (C := C) (movie := movie) k := by
  classical
  let W := C.cell k
  let across := fun u : Site 4 => W.lower ≤ u movie ∧ u movie < W.upper
  let all := (Finset.univ : Finset (Key D)).biUnion
    (fun p => (originalAt D p).cells ∪ (parkedAt D p).cells)
  have hFilter : all.filter across =
      extrudedRegion movie W.lower W.width (priorFootprint D k) ∪ (bornRegion D k).filter across := by
    have hRead := StraightMovieBridge.online_parkedChain_cell_readback C Finset.univ
      (fun p : Key D => p.1) (originalAt D) (parkedAt D)
      (fun p _ => ⟨(D p.1).original_start p.2, (D p.1).original_end p.2⟩)
      (fun p _ => ⟨(D p.1).parked_start p.2, (D p.1).parked_cut p.2, (D p.1).parked_end p.2⟩)
      k hk
    simpa only [all, across, W, priorFootprint_keys, bornRegion, Finset.filter_biUnion] using hRead
  ext u
  simp only [Finset.mem_inter]
  let slab := slit (base := base) (C := C) (movie := movie) k
  change (u ∈ physical ∪ all ∧ u ∈ slab) ↔ (u ∈ localWorld D physical k ∧ u ∈ slab)
  by_cases hu : u ∈ slab
  · have hW : W.lower + (W.width : ℤ) = W.upper := by have h := W.width_cast; omega
    have hU := (mem_extrudedRegion movie W.lower W.width base u).mp hu
    have ht : across u := ⟨hU.1, hW ▸ hU.2.1⟩
    have read := (Finset.mem_filter (s := all) (p := across) (a := u)).symm
    rw [hFilter] at read
    simp only [Finset.mem_union, Finset.mem_filter, ht, and_true] at read
    simp only [hu, and_true, Finset.mem_union, localWorld, W, read]
  · simp only [hu, and_false]

theorem bornRegion_eq (k : Fin C.count) :
    bornRegion D k.val = Finset.univ.biUnion
      (fun p : Fin (D k).count => ((D k).original p).cells ∪ ((D k).parked p).cells) := by
  classical
  ext u
  simp only [bornRegion, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨⟨j, p⟩, hj, hp⟩
    have e : j = k := Fin.ext hj
    subst j
    exact ⟨p, hp⟩
  · rintro ⟨p, hp⟩
    exact ⟨⟨k, p⟩, rfl, hp⟩

theorem card_keys (bound : ℕ → ℕ) (hBound : ∀ k : Fin C.count, (D k).count ≤ bound k.val) :
    Fintype.card (Key D) ≤ ∑ k ∈ Finset.range C.count, bound k := by
  rw [Fintype.card_sigma]
  simp only [Fintype.card_fin]
  exact (Finset.sum_le_sum (fun (k : Fin C.count) _ => hBound k)).trans_eq (Fin.sum_univ_eq_sum_range _ _)

/-- All slab certificates use only the current birth and the earlier
parked footprints. Placement in the full world follows from their timing. -/
theorem positiveStage {P : Finset (Box 4)} {scale : ℕ}
    (physical : Finset (Site 4)) (state : ℕ → ArrayBoundary P movie scale)
    (hM : ∀ R ∈ P, (R movie : ℕ) ∣ (M : ℕ)) (hCount : 0 < C.count)
    (hStep : ∀ k : Fin C.count, ∃ input output : ArrayBoundary P movie scale,
      input.PhaseMatched M (state k.val) ∧ output.PhaseMatched M (state (k.val + 1)) ∧
      PositiveArrayStage base input output
        (localWorld D physical k.val ∩ slit (base := base) (C := C) (movie := movie) k.val)
        (C.cell k.val).lower (C.cell k.val).width) :
    ∃ input output : ArrayBoundary P movie scale,
      input.PhaseMatched M (state 0) ∧ output.PhaseMatched M (state C.count) ∧
      PositiveArrayStage base input output
        (fullWorld D physical ∩ extrudedRegion movie start C.height base) start C.height := by
  classical
  let reserve (k : ℕ) := fullWorld D physical ∩ slit (base := base) (C := C) (movie := movie) k
  have all (k : ℕ) : ∃ input output : ArrayBoundary P movie scale, k < C.count →
      input.PhaseMatched M (state k) ∧ output.PhaseMatched M (state (k + 1)) ∧
      PositiveArrayStage base input output (reserve k) (C.cell k).lower (C.cell k).width := by
    by_cases hk : k < C.count
    · obtain ⟨input, output, hInput, hOutput, hStage⟩ := hStep ⟨k, hk⟩
      dsimp only at hStage
      rw [← fullWorld_cell D physical k hk] at hStage
      exact ⟨input, output, fun _ => ⟨hInput, hOutput, hStage⟩⟩
    · exact ⟨state k, state (k + 1), fun h => (hk h).elim⟩
  choose input output h using all
  let n := C.count - 1
  have hn : n + 1 = C.count := by dsimp only [n]; omega
  have hStages (k : ℕ) (hk : k ≤ n) :
      PositiveArrayStage base (input k) (output k) (reserve k) (C.cell k).lower (C.cell k).width :=
    (h k (by omega)).2.2
  have hCuts (k : ℕ) (hk : k < n) :
      (C.cell (k + 1)).lower = (C.cell k).lower + ((C.cell k).width : ℤ) := by
    have hw := (C.cell k).width_cast
    rw [C.cell_next (by omega)] at hw
    omega
  have hPhase (k : ℕ) (hk : k < n) : (output k).PhaseMatched M (input (k + 1)) :=
    ArrayBoundary.phaseMatched_trans (h k (by omega)).2.1
      (ArrayBoundary.phaseMatched_symm (h (k + 1) (by omega)).1)
  obtain ⟨_, hWhole⟩ := PositiveArrayStage.concat_periodic M hM
    (fun k => (C.cell k).lower) (fun k => (C.cell k).width) input output reserve n hStages
    (fun k hk => C.cell_width_dvd (by omega)) hCuts hPhase
  let elapsed := (Finset.range n).sum (fun k => (C.cell k).width)
  have hElapsed : (M : ℕ) ∣ elapsed :=
    Finset.dvd_sum (fun k hk => C.cell_width_dvd ((Finset.mem_range.mp hk).trans_le (by omega)))
  have hLast := ((h n (by omega)).2.1).shiftHeight_left hElapsed
  rw [hn] at hLast
  have hStart := (C.cell_lower hCount).trans C.origin
  have hReserve := C.physicalReserve_biUnion movie base (fullWorld D physical)
  change (Finset.range C.count).biUnion reserve = _ at hReserve
  rw [hn, hStart, hReserve] at hWhole
  exact ⟨input 0, (output n).shiftHeight elapsed, (h 0 hCount).1, hLast, hWhole⟩

end OutsideCellBatch
end ContinuousRectangleTilings.ProjectedArray
