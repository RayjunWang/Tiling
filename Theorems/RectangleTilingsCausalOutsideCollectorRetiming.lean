import Theorems.RectangleTilingsCausalOutsideConstruction
import Theorems.RectangleTilingsUnaryParkedCollectorArrivals

/-! Set each parked connector's actual collector arrival after the
outside was built. Every earlier slab keeps the identical reserve. -/

set_option autoImplicit false
set_option maxHeartbeats 4800000
noncomputable section

namespace ContinuousRectangleTilings.ProjectedArray.OutsideCellBatch

open scoped Classical

variable {M : ℕ+} {movie : Fin 4} {start finish : ℤ}
  {C : LiteralMovieChronology start finish M} {base : Finset (Site 3)}
  (D : ∀ k : Fin C.count, OutsideCellBatch C movie base k)
  (Y : Key D → StraightMovieBridge M movie)
  (hOut : ∀ p : Key D, (Y p).outgoing = (parkedAt D p).outgoing)
  (hArrival : ∀ p : Key D, finish ≤ (Y p).arrival)

def withCollectorArrivals (k : Fin C.count) : OutsideCellBatch C movie base k where
  count := (D k).count
  original := (D k).original
  parked p := Y ⟨k, p⟩
  original_start := (D k).original_start
  original_end := (D k).original_end
  parked_start p := by rw [hOut ⟨k, p⟩]; exact (D k).parked_start p
  parked_cut p := by rw [StraightMovieBridge.cut, hOut ⟨k, p⟩]; exact (D k).parked_cut p
  parked_end p := hArrival ⟨k, p⟩
  parked_inside p := by rw [hOut ⟨k, p⟩]; exact (D k).parked_inside p

theorem withCollectorArrivals_before (physical : Finset (Site 4)) (lo : ℤ) (height : ℕ)
    (hEnd : lo + (height : ℤ) ≤ finish) :
    fullWorld (withCollectorArrivals D Y hOut hArrival) physical ∩ extrudedRegion movie lo height base =
      fullWorld D physical ∩ extrudedRegion movie lo height base := by
  let E := withCollectorArrivals D Y hOut hArrival
  let slab := extrudedRegion movie lo height base
  have hY (p : Key D) (u : Site 4) (hu : u ∈ slab) :
      u ∈ (Y p).cells ↔ u ∈ (parkedAt D p).cells := by
    rw [(Y p).movieCells_mem, (parkedAt D p).movieCells_mem, hOut p]
    have hBefore := ((mem_extrudedRegion movie lo height base u).mp hu).2.1.trans_le hEnd
    have hP := (D p.1).parked_end p.2
    have hYN := Int.natCast_nonneg (Y p).arrivalWidth
    have hXN := Int.natCast_nonneg (parkedAt D p).arrivalWidth
    change finish ≤ (parkedAt D p).arrival at hP
    have hN := hArrival p
    have h₁ : u movie < (Y p).arrival + ((Y p).arrivalWidth : ℤ) := by omega
    have h₂ : u movie < (parkedAt D p).arrival + ((parkedAt D p).arrivalWidth : ℤ) := by omega
    simp only [h₁, h₂, true_and]
  ext u
  simp only [fullWorld, Finset.mem_inter, Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and]
  change (u ∈ physical ∨ ∃ p : Key D, u ∈ (originalAt D p).cells ∨ u ∈ (Y p).cells) ∧ u ∈ slab ↔
    (u ∈ physical ∨ ∃ p : Key D, u ∈ (originalAt D p).cells ∨ u ∈ (parkedAt D p).cells) ∧ u ∈ slab
  constructor
  · rintro ⟨hPhys | ⟨p, hX | hY'⟩, hSlab⟩
    · exact ⟨Or.inl hPhys, hSlab⟩
    · exact ⟨Or.inr ⟨p, Or.inl hX⟩, hSlab⟩
    · exact ⟨Or.inr ⟨p, Or.inr ((hY p u hSlab).mp hY')⟩, hSlab⟩
  · rintro ⟨hPhys | ⟨p, hX | hY'⟩, hSlab⟩
    · exact ⟨Or.inl hPhys, hSlab⟩
    · exact ⟨Or.inr ⟨p, Or.inl hX⟩, hSlab⟩
    · exact ⟨Or.inr ⟨p, Or.inr ((hY p u hSlab).mpr hY')⟩, hSlab⟩

end ContinuousRectangleTilings.ProjectedArray.OutsideCellBatch
