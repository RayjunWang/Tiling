import Theorems.RectangleTilingsGroupedArrayStreams

/-! Read the exact track inventories from the two projected partitions. -/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings.ProjectedArray

open scoped BigOperators

variable {P : Finset (Box 4)}

theorem ArrayTrack.birthRow_eq_succ_iff (M : ℕ+) (p : ArrayTrack P) (r : Fin (M : ℕ))
    (h : p.source.height < (M : ℕ)) :
    p.birthRow M = r.succ ↔ p.kind ≠ .input ∧ p.source.height = r.val := by
  by_cases hI : p.kind = .input
  · rw [birthRow, if_pos hI]
    exact ⟨fun h => (Fin.succ_ne_zero r h.symm).elim, fun h => (h.1 hI).elim⟩
  · simp [birthRow, hI, Nat.mod_eq_of_lt h, Fin.ext_iff]

theorem ArrayTrack.deathColumn_eq_succ_iff (M : ℕ+) (i : Fin 4) (p : ArrayTrack P) (r : Fin (M : ℕ)) :
    p.deathColumn M i = r.succ ↔ p.kind ≠ .output ∧ (p.after i).height % (M : ℕ) = r.val := by
  by_cases hO : p.kind = .output
  · rw [deathColumn, if_pos hO]
    exact ⟨fun h => (Fin.succ_ne_zero r h.symm).elim, fun h => (h.1 hO).elim⟩
  · simp [deathColumn, hO, Fin.ext_iff]

/-- Every active geometric strip inherits the exact zero footprint sum
for its own row, with literal input and output slots distinguished. -/
theorem ArrayTrack.gridStrips_neutral {ι : Type*} (M : ℕ+) (i : Fin 4)
    (I : Finset ι) (t : ι → ArrayTrack P) (a : ι → Atom P) (T : Multiset (ArrayTrack P))
    (hT : I.val.map t = T) (hSource : ∀ j ∈ I, (t j).source.height < (M : ℕ))
    (hCharge : ∀ j ∈ I, footprintCharge M i (a j) = footprintCharge M i (t j).source)
    (hZero : ∀ k : Fin (M : ℕ),
      inventoryCharge M i (phaseHeightRow M (ArrayTrack.birthInventory T) k) = 0 ∧
      inventoryCharge M i (phaseHeightRow M (ArrayTrack.deathInventory T M i) k) = 0)
    (r : Fin (M : ℕ)) (hr : 0 < r.val) :
    (∑ j ∈ I with (t j).birthRow M = r.succ, footprintCharge M i (a j)) = 0 ∧
    (∑ j ∈ I with (t j).deathColumn M i = r.succ, footprintCharge M i (a j)) = 0 := by
  obtain ⟨hB, hD⟩ := ArrayTrack.indexed_footprintRows_neutral M i I t a T hT hCharge hZero r hr
  have hBirth : I.filter (fun j => (t j).birthRow M = r.succ) =
      I.filter (fun j => (t j).kind ≠ .input ∧ (t j).source.height = r.val) := by
    ext j
    simp only [Finset.mem_filter]
    exact and_congr_right (fun hj => (t j).birthRow_eq_succ_iff M r (hSource j hj))
  have hDeath : I.filter (fun j => (t j).deathColumn M i = r.succ) =
      I.filter (fun j => (t j).kind ≠ .output ∧ ((t j).after i).height % (M : ℕ) = r.val) := by
    ext j
    simp only [Finset.mem_filter, ArrayTrack.deathColumn_eq_succ_iff]
  exact ⟨by rwa [hBirth], by rwa [hDeath]⟩

end ContinuousRectangleTilings.ProjectedArray

