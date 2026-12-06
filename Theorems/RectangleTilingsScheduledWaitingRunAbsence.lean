import Theorems.RectangleTilingsScheduledRunReserves
import Theorems.RectangleTilingsScheduledWaitingReadback

/-! Allocated complete base-run wrappers have no cells in an actual
event-free middle gap, including the cap-attached wrapper cases. -/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

theorem ScheduledRunReserve.not_active_in_waiting_gap
    {A B W : HalfOpenLatticeBox 4} {movie normal : Fin 4}
    {bottom top expansion : ℕ} {band : EventInterval}
    (R : ScheduledRunReserve A B W movie normal bottom top expansion band)
    (lo : ℤ) (height : ℕ)
    (hSpan : A.lower movie + (bottom : ℤ) ≤ lo ∧ lo + (height : ℤ) ≤ A.upper movie - (top : ℤ))
    (hClear : band.upper ≤ lo ∨ lo + (height : ℤ) ≤ band.lower)
    (z : ℤ) (hz : lo ≤ z ∧ z < lo + (height : ℤ)) :
    ¬ (W.lower movie ≤ z ∧ z < W.upper movie) := by
  intro hw
  rcases hClear with hc | hc
  · by_cases hu : band.upper = A.upper movie - (top : ℤ)
    · omega
    · have h := R.in_band.2
      rw [runBandUpper, if_neg hu] at h
      omega
  · by_cases hl : band.lower = A.lower movie + (bottom : ℤ)
    · omega
    · have h := R.in_band.1
      rw [runBandLower, if_neg hl] at h
      omega

/-- The entire allocated wrapper family, not merely its original raw
runs, is absent from the waiting slab. No wrapper is truncated or
replaced when composing the actual waiting stage. -/
theorem scheduledRunFamily_waiting_gap_disjoint {ι β : Type}
    (I : Finset ι) (bands : Finset β) (band : β → EventInterval) (owner : ι → β)
    (A : HalfOpenLatticeBox 4) (B W : ι → HalfOpenLatticeBox 4) (movie : Fin 4)
    (normal : ι → Fin 4) (bottom top expansion : ℕ)
    (R : ∀ p ∈ I, ScheduledRunReserve A (B p) (W p) movie (normal p) bottom top expansion (band (owner p)))
    (hOwner : ∀ p ∈ I, owner p ∈ bands) (base : Finset (Site 3)) (lo : ℤ) (height : ℕ)
    (hSpan : A.lower movie + (bottom : ℤ) ≤ lo ∧ lo + (height : ℤ) ≤ A.upper movie - (top : ℤ))
    (hClear : ∀ b ∈ bands, (band b).upper ≤ lo ∨ lo + (height : ℤ) ≤ (band b).lower) :
    Disjoint (I.biUnion fun p => (W p).finsetCells) (extrudedRegion movie lo height base) := by
  classical
  apply Finset.disjoint_left.mpr
  intro x hx hy
  obtain ⟨p, hp, hx⟩ := Finset.mem_biUnion.mp hx
  obtain ⟨hl, hu, _⟩ := (mem_extrudedRegion _ _ _ _ _).mp hy
  exact (R p hp).not_active_in_waiting_gap lo height hSpan (hClear _ (hOwner p hp))
    (x movie) ⟨hl, hu⟩ (((W p).mem_finsetCells_iff _).mp hx movie)

end ContinuousRectangleTilings
