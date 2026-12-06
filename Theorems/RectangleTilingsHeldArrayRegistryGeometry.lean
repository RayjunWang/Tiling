import Theorems.RectangleTilingsCausalHoldingRoomCatalogue
import Theorems.RectangleTilingsOrdinaryRecodingRegistry

/-! The literal carrier keys determine the active projected array boxes,
regardless of which periodic representative supplies their heights. -/

set_option autoImplicit false
set_option maxHeartbeats 6800000
noncomputable section

namespace ContinuousRectangleTilings.ProjectedArray.CausalHoldingRoomCatalogue

open scoped Classical

variable {P : Finset (Box 4)} {movie : Fin 4} {scale : ℕ} {M : ℕ+} {events mesh gap : ℕ}
  {room : MovieEndpointTag M events → HalfOpenLatticeBox 3} {held : ArrayBoundary P movie scale}
  (H : CausalHoldingRoomCatalogue room mesh gap held)

theorem carrier_in_local_room (p : ArrayCarrier P) (hp : p ∈ held.carriers) :
    ∃ z : H.Slot, ∀ j,
      (H.room z).lower j + (gap : ℤ) ≤ (arrayFootprint movie (held.atom p) scale).lower j ∧
      (arrayFootprint movie (held.atom p) scale).upper j + (gap : ℤ) ≤ (H.room z).upper j := by
  rw [H.covers] at hp
  obtain ⟨z, _, hz⟩ := Finset.mem_biUnion.mp hp
  exact ⟨z, fun j => H.clear z p hz j⟩

theorem carrier_nested_in_compartment (p : ArrayCarrier P) (hp : p ∈ held.carriers) :
    ∃ z : H.Slot, (arrayFootprint movie (held.atom p) scale).IsNestedIn (room (H.owner z)) := by
  obtain ⟨z, hz⟩ := H.carrier_in_local_room p hp
  refine ⟨z, fun j => ?_⟩
  obtain ⟨hl, hu⟩ := hz j
  obtain ⟨hcL, _, hcU⟩ := H.nested z j
  have hg := Int.natCast_nonneg gap
  exact ⟨hcL.trans (by omega), arrayFootprint_ordered movie (held.atom p) scale j, (by omega :
    (arrayFootprint movie (held.atom p) scale).upper j ≤ (H.room z).upper j).trans hcU⟩

include H in
theorem carrier_pairwise : (held.carriers : Set (ArrayCarrier P)).Pairwise fun p q =>
    (arrayFootprint movie (held.atom p) scale).SeparatedBy (arrayFootprint movie (held.atom q) scale) (gap : ℤ) := by
  intro p hp q hq hne
  have hp' : p ∈ held.carriers := hp
  have hq' : q ∈ held.carriers := hq
  rw [H.covers] at hp' hq'
  obtain ⟨z, _, hz⟩ := Finset.mem_biUnion.mp hp'
  obtain ⟨u, _, hu⟩ := Finset.mem_biUnion.mp hq'
  by_cases he : z = u
  · subst u
    exact H.arrayApart z hz hu hne
  · obtain ⟨j, hs | hs⟩ := H.apart he
    · have h1 := (H.clear z p hz j).2
      have h2 := (H.clear u q hu j).1
      have hg := Int.natCast_nonneg gap
      exact ⟨j, Or.inl (by dsimp only [ArrayBoundary.atom, arrayFootprint] at h1 h2 ⊢; omega)⟩
    · have h1 := (H.clear z p hz j).1
      have h2 := (H.clear u q hu j).2
      have hg := Int.natCast_nonneg gap
      exact ⟨j, Or.inr (by dsimp only [ArrayBoundary.atom, arrayFootprint] at h1 h2 ⊢; omega)⟩

theorem carrier_width (hM : ∀ T ∈ P, ∀ j, (T j : ℕ) ∣ (M : ℕ)) (p : ArrayCarrier P) (j : Fin 3) :
    (scale : ℤ) ≤ (arrayFootprint movie (held.atom p) scale).upper j - (arrayFootprint movie (held.atom p) scale).lower j ∧
      (arrayFootprint movie (held.atom p) scale).upper j - (arrayFootprint movie (held.atom p) scale).lower j ≤
        ((scale * (M : ℕ) : ℕ) : ℤ) := by
  rw [arrayFootprint_width]
  have hp : 0 < ((held.atom p).tile.val (movie.succAbove j) : ℕ) := ((held.atom p).tile.val (movie.succAbove j)).pos
  have hs := Nat.le_of_dvd M.pos (hM p.1.val p.1.property (movie.succAbove j))
  exact ⟨Int.ofNat_le.mpr (Nat.le_mul_of_pos_right _ hp), Int.ofNat_le.mpr (Nat.mul_le_mul_left _ hs)⟩

end ContinuousRectangleTilings.ProjectedArray.CausalHoldingRoomCatalogue
