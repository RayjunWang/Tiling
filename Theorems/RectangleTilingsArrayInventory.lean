import Theorems.RectangleTilingsArrayCharge
import Theorems.RectangleTilingsPositiveInventory

/-!
# Positive sequences of original array updates

Use the tile-spaced phase row to reverse each individual height update.
A zero polynomial inventory is neutral separately at every positive
height, as seen by consecutive coefficient differences.
-/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings.ProjectedArray

open scoped BigOperators

variable {P : Finset (Box 4)}

def inventoryCharge (M : ℕ+) (i : Fin 4) : Multiset (Atom P) →+ Polynomial (Base M) :=
  multisetInventoryCharge (atomCharge M i)

/-- An update length is the original normal side of that same tile. -/
def upwardAtom (i : Fin 4) (a b : Atom P) : Prop := b = heightUpdate i a

abbrev ArrayPath (M : ℕ+) (i : Fin 4) :=
  PositiveInventoryPath (inventoryCharge (P := P) M i) (singletonInventoryUpdate (upwardAtom i))

def inverseRow (M : ℕ+) (i : Fin 4) (a : Atom P) (j : Fin 3) : Multiset (Atom P) :=
  ((Finset.range ((M : ℕ) / (deleteAxisBox i a.tile.val j : ℕ))).erase 0).val.map
    (rowAtom i a j)

theorem inventoryCharge_inverseRow (M : ℕ+) (i : Fin 4) (a : Atom P) (j : Fin 3)
    (hdiv : (deleteAxisBox i a.tile.val j : ℕ) ∣ (M : ℕ)) :
    inventoryCharge M i (inverseRow M i a j) = -atomCharge M i a := by
  unfold inventoryCharge inverseRow
  change (((Finset.range ((M : ℕ) / (deleteAxisBox i a.tile.val j : ℕ))).erase 0).val.map
    (rowAtom i a j) |>.map (atomCharge M i)).sum = _
  rw [Multiset.map_map]
  exact atomCharge_row_erase_sum M i a j hdiv

theorem inverseRow_upward (M : ℕ+) (i : Fin 4) (a : Atom P) (j : Fin 3) :
    ArrayPath (P := P) M i (inverseRow M i a j) (inverseRow M i (heightUpdate i a) j) := by
  unfold inverseRow
  change PositiveInventoryPath (multisetInventoryCharge (atomCharge M i))
    (singletonInventoryUpdate (upwardAtom i))
    (((Finset.range ((M : ℕ) / (deleteAxisBox i a.tile.val j : ℕ))).erase 0).val.map (rowAtom i a j))
    (((Finset.range ((M : ℕ) / (deleteAxisBox i a.tile.val j : ℕ))).erase 0).val.map
      (rowAtom i (heightUpdate i a) j))
  apply positiveMultisetPath_map_updates
  intro k _
  exact (heightUpdate_rowAtom i a j k).symm

theorem arrayPath_reverse_heightUpdate (M : ℕ+) (i : Fin 4) (a : Atom P)
    (j : Fin 3) (hdiv : (deleteAxisBox i a.tile.val j : ℕ) ∣ (M : ℕ)) :
    ArrayPath (P := P) M i ({heightUpdate i a} : Multiset (Atom P)) {a} := by
  apply positiveInventoryPath_reverse_of_inverse_row
    (u := inverseRow M i a j) (v := inverseRow M i (heightUpdate i a) j)
  · simpa only [inventoryCharge, multisetInventoryCharge_singleton] using
      inventoryCharge_inverseRow M i a j hdiv
  · simpa only [inventoryCharge, multisetInventoryCharge_singleton] using
      inventoryCharge_inverseRow M i (heightUpdate i a) j hdiv
  · exact inverseRow_upward M i a j

theorem arrayPath_iff_mem_updateGroup (M : ℕ+) (i : Fin 4)
    (hM : ∀ R ∈ P, ∀ j : Fin 4, (R j : ℕ) ∣ (M : ℕ)) (s t : Multiset (Atom P)) :
    ArrayPath (P := P) M i s t ↔
      inventoryCharge M i t - inventoryCharge M i s ∈
        inventoryUpdateGroup (inventoryCharge (P := P) M i) (singletonInventoryUpdate (upwardAtom i)) := by
  refine ⟨mem_updateGroup_of_positiveInventoryPath _ _, ?_⟩
  apply positiveInventoryPath_of_mem_updateGroup
  · apply multisetInventory_inverse_of_atom_inverse
    intro a
    exact ⟨inverseRow M i a 0, inventoryCharge_inverseRow M i a 0 (hM _ a.tile.property _)⟩
  · rintro _ _ ⟨a, b, rfl, rfl, rfl⟩
    exact arrayPath_reverse_heightUpdate M i a 0 (hM _ a.tile.property _)

theorem inventoryUpdateGroup_eq_heightUpdateGroup (M : ℕ+) (i : Fin 4) :
    inventoryUpdateGroup (inventoryCharge (P := P) M i) (singletonInventoryUpdate (upwardAtom i)) =
      heightUpdateGroup P M i := by
  unfold inventoryUpdateGroup heightUpdateGroup
  congr 1
  ext z
  constructor
  · rintro ⟨a, b, ⟨x, y, rfl, rfl, rfl⟩, rfl⟩
    refine ⟨x, ?_⟩
    simp only [inventoryCharge, multisetInventoryCharge_singleton]
  · rintro ⟨a, rfl⟩
    refine ⟨{a}, {heightUpdate i a}, ⟨a, heightUpdate i a, rfl, rfl, rfl⟩, ?_⟩
    simp only [inventoryCharge, multisetInventoryCharge_singleton]

/-- Exact equality in the polynomial relation quotient is equivalent to
a sequence of neutral operations and original upward height updates. -/
theorem arrayPath_iff_mem_relationIdeal (M : ℕ+) (i : Fin 4)
    (hM : ∀ R ∈ P, ∀ j : Fin 4, (R j : ℕ) ∣ (M : ℕ)) (s t : Multiset (Atom P)) :
    ArrayPath (P := P) M i s t ↔
      inventoryCharge M i t - inventoryCharge M i s ∈ relationIdeal P M i := by
  rw [arrayPath_iff_mem_updateGroup M i hM, inventoryUpdateGroup_eq_heightUpdateGroup,
    heightUpdateGroup_eq_relationIdeal]
  rfl

private theorem coeff_geometricFactor_X {A : Type*} [CommRing A] (n k : ℕ) :
    (geometricFactor (Polynomial.X : Polynomial A) n).coeff k = if k < n then 1 else 0 := by
  unfold geometricFactor
  rw [Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_X_pow, Finset.sum_ite_eq, Finset.mem_range]

theorem atomCharge_coeff (M : ℕ+) (i : Fin 4) (a : Atom P) (k : ℕ) :
    (atomCharge M i a).coeff k = if k < a.height then footprintCharge M i a else 0 := by
  unfold atomCharge
  rw [Polynomial.coeff_C_mul, coeff_geometricFactor_X]
  by_cases hk : k < a.height <;> simp [hk]

theorem inventoryCharge_coeff (M : ℕ+) (i : Fin 4) (s : Multiset (Atom P)) (k : ℕ) :
    (inventoryCharge M i s).coeff k =
      (s.map (fun a => if k < a.height then footprintCharge M i a else 0)).sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [← Multiset.singleton_add, map_add, Polynomial.coeff_add, ih]
    simp only [inventoryCharge, multisetInventoryCharge_singleton, atomCharge_coeff,
      Multiset.map_add, Multiset.map_singleton, Multiset.sum_add, Multiset.sum_singleton]

/-- The footprint charge at one literal positive height is recovered by
taking two consecutive coefficients of the inventory polynomial. -/
theorem inventoryCharge_heightRow (M : ℕ+) (i : Fin 4) (s : Multiset (Atom P)) (k : ℕ) :
    ((s.filter (fun a => a.height = k + 1)).map (footprintCharge M i)).sum =
      (inventoryCharge M i s).coeff k - (inventoryCharge M i s).coeff (k + 1) := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    have hone :
        (if a.height = k + 1 then footprintCharge M i a else 0) =
        (atomCharge M i a).coeff k - (atomCharge M i a).coeff (k + 1) := by
      rw [atomCharge_coeff, atomCharge_coeff]
      by_cases ha : a.height = k + 1
      · simp [ha]
      · by_cases hk : k + 1 < a.height
        · simp [ha, hk, (Nat.lt_succ_self k).trans hk]
        · have hk' : ¬ k < a.height := by omega
          simp [ha, hk, hk']
    have hcons (j : ℕ) :
        (inventoryCharge M i (a ::ₘ s)).coeff j =
          (atomCharge M i a).coeff j + (inventoryCharge M i s).coeff j := by
      rw [← Multiset.singleton_add, map_add, Polynomial.coeff_add]
      simp only [inventoryCharge, multisetInventoryCharge_singleton]
    rw [hcons, hcons]
    by_cases ha : a.height = k + 1
    · rw [Multiset.filter_cons_of_pos s ha, Multiset.map_cons, Multiset.sum_cons, ih]
      rw [if_pos ha] at hone
      rw [hone]
      abel
    · rw [Multiset.filter_cons_of_neg s ha, ih]
      simp only [if_neg ha] at hone
      rw [sub_eq_zero.mp hone.symm]
      abel

theorem neutral_inventory_heightRow (M : ℕ+) (i : Fin 4) (s : Multiset (Atom P))
    (hs : inventoryCharge M i s = 0) (k : ℕ) :
    ((s.filter (fun a => a.height = k + 1)).map (footprintCharge M i)).sum = 0 := by
  rw [inventoryCharge_heightRow, hs]
  simp

end ContinuousRectangleTilings.ProjectedArray

