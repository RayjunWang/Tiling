import Theorems.RectangleTilingsArrayInventory
import Theorems.RectangleTilingsArrayGeometry

/-!
# Positive representatives of projected-original footprint charges

The kernel contribution from a projected-neutral region is an ideal
of the period-base ring. Every element of that ideal is the charge of
a positive inventory of literal projected-original footprints.
-/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings.ProjectedArray

open scoped BigOperators

variable {P : Finset (Box 4)}

theorem projectedOriginalIdeal_map (P : Finset (Box 4)) (M : ℕ+) (i : Fin 4) :
    (rectangleChargeIdeal (deleteAxisPalette P i)).map
      (Ideal.Quotient.mk (rectangleChargeIdeal (periodPalette M))) = footprintIdeal P M i := by
  unfold rectangleChargeIdeal footprintIdeal
  rw [Ideal.map_span]
  congr 1
  ext c
  constructor
  · rintro ⟨f, ⟨B, hB, rfl⟩, rfl⟩
    obtain ⟨R, hR, rfl⟩ := Finset.mem_image.mp hB
    exact ⟨⟨R, hR⟩, rfl⟩
  · rintro ⟨R, rfl⟩
    exact ⟨_, ⟨deleteAxisBox i R.val, Finset.mem_image_of_mem _ R.property, rfl⟩, rfl⟩

theorem periodCharge_mem_footprintIdeal_of_projected_zero (M : ℕ+) (i : Fin 4)
    (F : Finset (Site 3)) (h : finiteRegionCharge (deleteAxisPalette P i) F = 0) :
    finiteRegionCharge (periodPalette M) F ∈ footprintIdeal P M i := by
  let f : LaurentRing 3 := ∑ u ∈ F, latticeMonomial u
  have hf : f ∈ rectangleChargeIdeal (deleteAxisPalette P i) := by
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    simpa only [f, map_sum, finiteRegionCharge] using h
  rw [← projectedOriginalIdeal_map]
  have hmap := Ideal.mem_map_of_mem (Ideal.Quotient.mk (rectangleChargeIdeal (periodPalette M))) hf
  simpa only [f, map_sum, finiteRegionCharge] using hmap

def footprintInventoryCharge (M : ℕ+) (i : Fin 4) : Multiset (Atom P) →+ Base M :=
  multisetInventoryCharge (footprintCharge M i)

theorem footprintInventoryCharge_inverseRow (M : ℕ+) (i : Fin 4) (a : Atom P) (j : Fin 3)
    (hdiv : (deleteAxisBox i a.tile.val j : ℕ) ∣ (M : ℕ)) :
    footprintInventoryCharge M i (inverseRow M i a j) = -footprintCharge M i a := by
  let n := (M : ℕ) / (deleteAxisBox i a.tile.val j : ℕ)
  have hn : 0 < n := Nat.div_pos (Nat.le_of_dvd M.pos hdiv) (deleteAxisBox i a.tile.val j).pos
  have hs := Finset.sum_erase_add (Finset.range n)
    (fun k => footprintCharge M i (rowAtom i a j k)) (Finset.mem_range.mpr hn)
  dsimp only at hs
  rw [rowAtom_zero, footprintCharge_row_sum_eq_zero M i a j hdiv] at hs
  change (((Finset.range n).erase 0).val.map (rowAtom i a j) |>.map (footprintCharge M i)).sum =
    -footprintCharge M i a
  rw [Multiset.map_map]
  exact eq_neg_of_add_eq_zero_left hs

/-- Positive footprints contain an additive inverse for every entry,
using an actual tile-spaced period row. -/
def footprintInventoryGroup (M : ℕ+) (i : Fin 4)
    (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)) : AddSubgroup (Base M) where
  carrier := Set.range (footprintInventoryCharge (P := P) M i)
  zero_mem' := ⟨0, by simp⟩
  add_mem' := by
    rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩
    exact ⟨a + b, map_add _ _ _⟩
  neg_mem' := by
    rintro _ ⟨s, rfl⟩
    exact multisetInventory_inverse_of_atom_inverse (footprintCharge M i)
      (fun a => ⟨inverseRow M i a 0, footprintInventoryCharge_inverseRow M i a 0
        (hM a.tile.val a.tile.property (i.succAbove 0))⟩) s
private theorem footprint_generator_mul_mem (M : ℕ+) (i : Fin 4)
    (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)) (R : ↥P) (c : Base M) :
    c * projectedTileCharge M i R ∈ footprintInventoryGroup M i hM := by
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective c
  refine AddMonoidAlgebra.induction_on
    (p := fun f : LaurentRing 3 =>
      Ideal.Quotient.mk (rectangleChargeIdeal (periodPalette M)) f * projectedTileCharge M i R ∈
        footprintInventoryGroup M i hM) f ?_ ?_ ?_
  · intro u
    refine ⟨({⟨R, u, 0⟩} : Multiset (Atom P)), ?_⟩
    simp only [footprintInventoryCharge, multisetInventoryCharge_singleton, footprintCharge,
      faceChargeMonomial, latticeMonomial]
  · intro x y hx hy
    rw [map_add, add_mul]
    exact (footprintInventoryGroup M i hM).add_mem hx hy
  · intro z x hx
    simpa [Algebra.smul_def, mul_assoc] using (footprintInventoryGroup M i hM).zsmul_mem hx z

theorem footprintIdeal_eq_footprintInventoryGroup (M : ℕ+) (i : Fin 4)
    (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)) :
    (footprintIdeal P M i).toAddSubgroup = footprintInventoryGroup M i hM := by
  apply le_antisymm
  · intro f hf
    change f ∈ footprintIdeal P M i at hf
    have hmem (x : Base M) (hx : x ∈ footprintIdeal P M i) :
        ∀ c : Base M, c * x ∈ footprintInventoryGroup M i hM := by
      induction hx using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨R, rfl⟩ := hx
        exact fun c => footprint_generator_mul_mem M i hM R c
      | zero =>
        intro c
        simpa only [mul_zero] using (footprintInventoryGroup M i hM).zero_mem
      | add x y _ _ h₁ h₂ =>
        intro c
        rw [mul_add]
        exact (footprintInventoryGroup M i hM).add_mem (h₁ c) (h₂ c)
      | smul a x _ h =>
        intro c
        change c * (a * x) ∈ footprintInventoryGroup M i hM
        rw [← mul_assoc]
        exact h (c * a)
    simpa only [one_mul] using hmem f hf 1
  · rintro q ⟨s, rfl⟩
    change footprintInventoryCharge M i s ∈ footprintIdeal P M i
    induction s using Multiset.induction_on with
    | empty => exact (footprintIdeal P M i).zero_mem
    | cons a s ih =>
      rw [← Multiset.singleton_add, map_add]
      apply (footprintIdeal P M i).add_mem _ ih
      simpa only [footprintInventoryCharge, multisetInventoryCharge_singleton] using
        footprintCharge_mem_footprintIdeal M i a

/-- A projected-neutral region's period-base charge is representable
by a positive inventory of projected-original tile footprints. -/
theorem exists_positive_footprintInventory_of_projected_zero (M : ℕ+) (i : Fin 4)
    (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)) (F : Finset (Site 3))
    (h : finiteRegionCharge (deleteAxisPalette P i) F = 0) :
    ∃ s : Multiset (Atom P), footprintInventoryCharge M i s = finiteRegionCharge (periodPalette M) F := by
  have hf := periodCharge_mem_footprintIdeal_of_projected_zero M i F h
  change finiteRegionCharge (periodPalette M) F ∈ (footprintIdeal P M i).toAddSubgroup at hf
  rw [footprintIdeal_eq_footprintInventoryGroup M i hM] at hf
  exact hf

end ContinuousRectangleTilings.ProjectedArray
