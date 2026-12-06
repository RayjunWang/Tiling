import Theorems.RectangleTilingsRestrictedHeldRoomAtlas
import Theorems.RectangleTilingsCausalEndpointArrayPlacement

/-! The next ordinary event sees the same local holding rooms originally
used by its predecessors, even when their array heights have changed. -/

set_option autoImplicit false
set_option maxHeartbeats 6200000
noncomputable section

namespace ContinuousRectangleTilings.ProjectedArray

open scoped Classical

structure CausalHoldingRoomCatalogue {P : Finset (Box 4)} {movie : Fin 4} {scale : ℕ}
    {M : ℕ+} {events : ℕ} (compartment : MovieEndpointTag M events → HalfOpenLatticeBox 3)
    (mesh gap : ℕ) (held : ArrayBoundary P movie scale) where
  Slot : Type
  finiteSlots : Fintype Slot
  room : Slot → HalfOpenLatticeBox 3
  template : Slot → ArrayBoundary P movie scale
  owner : Slot → MovieEndpointTag M events
  covers : held.carriers = (@Finset.univ Slot finiteSlots).biUnion (fun z => (template z).carriers)
  nested : ∀ z, (room z).IsNestedIn (compartment (owner z))
  width : ∀ z j, (room z).upper j - (room z).lower j = (mesh : ℤ)
  grid : ∀ z j, (mesh : ℤ) ∣ (room z).lower j ∧ (mesh : ℤ) ∣ (room z).upper j
  apart : Pairwise fun z u => (room z).SeparatedBy (room u) 1
  clear : ∀ z p, p ∈ (template z).carriers → ∀ j,
    (room z).lower j + (gap : ℤ) ≤ (arrayFootprint movie ((template z).atom p) scale).lower j ∧
    (arrayFootprint movie ((template z).atom p) scale).upper j + (gap : ℤ) ≤ (room z).upper j
  arrayApart : ∀ z, ((template z).carriers : Set (ArrayCarrier P)).Pairwise fun p q =>
    (arrayFootprint movie ((template z).atom p) scale).SeparatedBy
      (arrayFootprint movie ((template z).atom q) scale) (gap : ℤ)

namespace CausalHoldingRoomCatalogue

variable {P : Finset (Box 4)} {movie : Fin 4} {scale : ℕ} {M : ℕ+} {events mesh gap : ℕ}
  {B : MovieEndpointTag M events → HalfOpenLatticeBox 3}
  {stored born next : ArrayBoundary P movie scale}

instance (H : CausalHoldingRoomCatalogue B mesh gap stored) : Fintype H.Slot := H.finiteSlots

def empty : CausalHoldingRoomCatalogue B mesh gap (ArrayBoundary.empty P movie scale) where
  Slot := Empty
  finiteSlots := inferInstance
  room := Empty.elim
  template := Empty.elim
  owner := Empty.elim
  covers := by simp [ArrayBoundary.empty]
  nested z := Empty.elim z
  width z := Empty.elim z
  grid z := Empty.elim z
  apart z := Empty.elim z
  clear z := Empty.elim z
  arrayApart z := Empty.elim z

def withCarriers (H : CausalHoldingRoomCatalogue B mesh gap stored)
    (same : next.carriers = stored.carriers) : CausalHoldingRoomCatalogue B mesh gap next where
  Slot := H.Slot
  finiteSlots := H.finiteSlots
  room := H.room
  template := H.template
  owner := H.owner
  covers := same.trans H.covers
  nested := H.nested
  width := H.width
  grid := H.grid
  apart := H.apart
  clear := H.clear
  arrayApart := H.arrayApart

def append (L : CausalHoldingRoomCatalogue B mesh gap stored) (R : CausalHoldingRoomCatalogue B mesh gap born)
    (hCross : ∀ z u, (L.room z).SeparatedBy (R.room u) 1)
    (hNext : next.carriers = stored.carriers ∪ born.carriers) : CausalHoldingRoomCatalogue B mesh gap next where
  Slot := L.Slot ⊕ R.Slot
  finiteSlots := inferInstance
  room := Sum.elim L.room R.room
  template := Sum.elim L.template R.template
  owner := Sum.elim L.owner R.owner
  covers := by
    rw [hNext, L.covers, R.covers]
    ext p
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_union]
    exact ⟨fun h => h.elim (fun ⟨z, hz⟩ => ⟨.inl z, hz⟩) (fun ⟨z, hz⟩ => ⟨.inr z, hz⟩),
      fun ⟨z, hz⟩ => z.casesOn (fun t ht => Or.inl ⟨t, ht⟩) (fun t ht => Or.inr ⟨t, ht⟩) hz⟩
  nested := fun | .inl z => L.nested z | .inr z => R.nested z
  width := fun | .inl z => L.width z | .inr z => R.width z
  grid := fun | .inl z => L.grid z | .inr z => R.grid z
  apart := by
    rintro (z | z) (u | u) hn
    · exact L.apart (fun h => hn (congrArg Sum.inl h))
    · exact hCross z u
    · exact (hCross u z).symm
    · exact R.apart (fun h => hn (congrArg Sum.inr h))
  clear := fun | .inl z => L.clear z | .inr z => R.clear z
  arrayApart := fun | .inl z => L.arrayApart z | .inr z => R.arrayApart z

theorem rooms_apart_of_distinct_compartments
    (L : CausalHoldingRoomCatalogue B mesh gap stored) (R : CausalHoldingRoomCatalogue B mesh gap born)
    (hCompartment : Pairwise fun a b => (B a).SeparatedBy (B b) 1)
    (hFresh : ∀ z u, L.owner z ≠ R.owner u) (z : L.Slot) (u : R.Slot) :
    (L.room z).SeparatedBy (R.room u) 1 := by
  have hx := (hCompartment (hFresh z u)).mono_endpoints
    (fun j => ⟨(L.nested z j).1, (L.nested z j).2.2⟩)
  exact (hx.symm.mono_endpoints (fun j => ⟨(R.nested u j).1, (R.nested u j).2.2⟩)).symm

theorem slot_count_append (L : CausalHoldingRoomCatalogue B mesh gap stored)
    (R : CausalHoldingRoomCatalogue B mesh gap born)
    (hCross : ∀ z u, (L.room z).SeparatedBy (R.room u) 1)
    (hNext : next.carriers = stored.carriers ∪ born.carriers) :
    Fintype.card (L.append R hCross hNext).Slot = Fintype.card L.Slot + Fintype.card R.Slot :=
  Fintype.card_sum

theorem grid_phase (H : CausalHoldingRoomCatalogue B mesh gap stored) (z : H.Slot) (j : Fin 3) :
    (H.room z).lower j ≡ 0 [ZMOD (mesh : ℤ)] ∧ (H.room z).upper j ≡ 0 [ZMOD (mesh : ℤ)] :=
  ⟨Int.modEq_zero_iff_dvd.mpr (H.grid z j).1, Int.modEq_zero_iff_dvd.mpr (H.grid z j).2⟩

end CausalHoldingRoomCatalogue
end ContinuousRectangleTilings.ProjectedArray
