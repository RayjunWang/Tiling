import Theorems.RectangleTilingsSelectedArrayUpdates

/-! Footprint neutrality for the actual placed birth rows and death columns. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section

namespace ContinuousRectangleTilings.ProjectedArray

open scoped BigOperators

variable {P : Finset (Box 4)}

theorem footprintCharge_sum_zero_of_neutral_indexed {ι : Type*} (M : ℕ+) (i : Fin 4)
    (I : Finset ι) (a : ι → Atom P) (k : ℕ) (hk : 0 < k)
    (hHeight : ∀ j ∈ I, (a j).height = k)
    (hZero : inventoryCharge M i (placedArrayInventory I a) = 0) :
    ∑ j ∈ I, footprintCharge M i (a j) = 0 := by
  classical
  let row := placedArrayInventory I a
  have hLen : ∀ p ∈ row, p.height = k := by
    intro p hp
    obtain ⟨j, hj, rfl⟩ := Multiset.mem_map.mp hp
    exact hHeight j hj
  have hH := neutral_inventory_heightRow M i row hZero (k - 1)
  have hk' : k - 1 + 1 = k := by omega
  rw [hk', Multiset.filter_eq_self.mpr hLen] at hH
  change ((I.val.map a).map (footprintCharge M i)).sum = 0 at hH
  rw [Multiset.map_map] at hH
  exact hH

/-- The placed footprints of each nonzero birth residue and death
residue have zero period-base charge, including their anchor phases. -/
theorem ArrayTrack.indexed_footprintRows_neutral {ι : Type*} (M : ℕ+) (i : Fin 4)
    (I : Finset ι) (t : ι → ArrayTrack P) (a : ι → Atom P)
    (T : Multiset (ArrayTrack P)) (hT : I.val.map t = T)
    (hPhase : ∀ j ∈ I, footprintCharge M i (a j) = footprintCharge M i (t j).source)
    (hZero : ∀ k : Fin (M : ℕ),
      inventoryCharge M i (phaseHeightRow M (ArrayTrack.birthInventory T) k) = 0 ∧
      inventoryCharge M i (phaseHeightRow M (ArrayTrack.deathInventory T M i) k) = 0)
    (k : Fin (M : ℕ)) (hk : 0 < k.val) :
    (∑ j ∈ I with (t j).kind ≠ .input ∧ (t j).source.height = k.val, footprintCharge M i (a j)) = 0 ∧
    (∑ j ∈ I with (t j).kind ≠ .output ∧ ((t j).after i).height % (M : ℕ) = k.val,
      footprintCharge M i (a j)) = 0 := by
  classical
  let B := I.filter fun j => (t j).kind ≠ .input ∧ (t j).source.height = k.val
  let D := I.filter fun j => (t j).kind ≠ .output ∧ ((t j).after i).height % (M : ℕ) = k.val
  let aa (j : ι) := (t j).source
  let bb (j : ι) := ((t j).after i).heightResidue M
  have hb : phaseHeightRow M (ArrayTrack.birthInventory T) k = placedArrayInventory B aa := by
    rw [← hT]
    simp only [phaseHeightRow, ArrayTrack.birthInventory, Multiset.filter_map, Function.comp_def,
      Multiset.map_map, placedArrayInventory, B, aa, Finset.filter_val, Multiset.filter_filter]
    congr 1
    ext j
    simp only [Multiset.count_filter, and_comm]
  have hd : phaseHeightRow M (ArrayTrack.deathInventory T M i) k = placedArrayInventory D bb := by
    rw [← hT]
    simp only [phaseHeightRow, ArrayTrack.deathInventory, Multiset.filter_map, Function.comp_def,
      Multiset.map_map, placedArrayInventory, D, bb, Finset.filter_val, Multiset.filter_filter, Atom.heightResidue]
    congr 1
    ext j
    simp only [Multiset.count_filter, and_comm]
  have bZero := footprintCharge_sum_zero_of_neutral_indexed M i B aa k.val hk
    (fun j hj => (Finset.mem_filter.mp hj).2.2) (hb ▸ (hZero k).1)
  have dZero := footprintCharge_sum_zero_of_neutral_indexed M i D bb k.val hk
    (fun j hj => (Finset.mem_filter.mp hj).2.2) (hd ▸ (hZero k).2)
  constructor
  · change (∑ j ∈ B, footprintCharge M i (a j)) = 0
    rw [← bZero]
    exact Finset.sum_congr rfl (fun j hj => hPhase j (Finset.mem_filter.mp hj).1)
  · change (∑ j ∈ D, footprintCharge M i (a j)) = 0
    rw [← dZero]
    apply Finset.sum_congr rfl
    intro j hj
    have hP := hPhase j (Finset.mem_filter.mp hj).1
    rw [hP]
    have h := (t j).after_tile_anchor i
    simp only [bb, footprintCharge, Atom.heightResidue, h.1, h.2]


/-- One fixed period-multiple height works for the birth, update, and
death stages. All nonzero residues admit an interior representative with
the same prescribed clearance on both sides. -/
theorem exists_parallelArrayMovie_height (M : ℕ+) (pad : ℕ) :
    ∃ offset H : ℕ, (M : ℕ) ∣ offset ∧ (M : ℕ) ∣ H ∧ 2 * (M : ℕ) ≤ H ∧
      ∀ r < (M : ℕ),
        pad ≤ offset + r ∧ offset + r + pad ≤ H ∧ Nat.ModEq (M : ℕ) (offset + r) r := by
  let offset := (pad + 1) * (M : ℕ)
  let H := 2 * offset + 2 * (M : ℕ)
  have hOffset : (M : ℕ) ∣ offset := dvd_mul_left _ _
  have hRoom : pad + 1 ≤ offset := by
    have h : 1 ≤ (M : ℕ) := M.pos
    simpa only [offset, Nat.mul_one] using Nat.mul_le_mul_left (pad + 1) h
  have hH : (M : ℕ) ∣ H := dvd_add (dvd_mul_of_dvd_right hOffset _) (dvd_mul_left _ _)
  refine ⟨offset, H, hOffset, hH, by dsimp [H]; omega, ?_⟩
  intro r hr
  refine ⟨by omega, ?_, ?_⟩
  · dsimp [H]
    omega
  · simpa only [zero_add] using (Nat.modEq_zero_iff_dvd.mpr hOffset).add (Nat.ModEq.refl r)

end ContinuousRectangleTilings.ProjectedArray

