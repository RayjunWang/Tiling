import Theorems.RectangleTilingsTransverseCombLeadFamily

/-! Select actual deck and spine intervals in a possibly unaligned ambient box. -/
set_option autoImplicit false
set_option maxHeartbeats 3200000
noncomputable section

namespace ContinuousRectangleTilings

open RectilinearNetworkSkeleton

/-- The actual grid enclosure leaves one common interior fat margin.
The deck and spine run in the uppermost reserved grid levels. Their
finite label capacities follow from literal endpoint spacing. -/
theorem exists_inwardRegularCombShelves (B : HalfOpenLatticeBox 3)
    (T fat : ℕ) (reserve : Fin 3 → ℕ) (hT : 0 < T)
    (hWidth : ∀ j, 2 * (fat : ℤ) + ((reserve j : ℤ) + 2) * gridPitch T ≤ B.upper j - B.lower j) :
    ∃ grid : HalfOpenLatticeBox 3,
      (∀ j, B.lower j + (fat : ℤ) ≤ grid.lower j * gridPitch T ∧
        grid.upper j * gridPitch T + (fat : ℤ) ≤ B.upper j) ∧
      (∀ j, grid.lower j ≤ grid.upper j - (reserve j : ℤ)) ∧
      ∀ p : Site 3,
        (∀ j, B.lower j + (fat : ℤ) + gridPitch T ≤ (placedGridRoom T p).lower j ∧
          (placedGridRoom T p).upper j + (fat : ℤ) + ((reserve j : ℤ) + 1) * gridPitch T ≤ B.upper j) →
        p ∈ grid.cells ∧ ∀ j, p j < grid.upper j - (reserve j : ℤ) := by
  let pitch := gridPitch T
  have hp : 0 < pitch := by dsimp [pitch, gridPitch]; positivity
  let grid : HalfOpenLatticeBox 3 := ⟨fun j => (B.lower j + (fat : ℤ) + pitch - 1) / pitch,
    fun j => (B.upper j - (fat : ℤ)) / pitch⟩
  have hL (j : Fin 3) : B.lower j + (fat : ℤ) ≤ grid.lower j * pitch ∧
      grid.lower j * pitch < B.lower j + (fat : ℤ) + pitch := by
    let x := B.lower j + (fat : ℤ) + pitch - 1
    have hDiv := Int.mul_ediv_add_emod x pitch
    rw [mul_comm pitch (x / pitch)] at hDiv
    have hMod := Int.emod_nonneg x hp.ne'
    have hMod' := Int.emod_lt_of_pos x hp
    change B.lower j + (fat : ℤ) ≤ (x / pitch) * pitch ∧ (x / pitch) * pitch < B.lower j + (fat : ℤ) + pitch
    dsimp only [x] at hDiv hMod hMod' ⊢
    omega
  have hU (j : Fin 3) : B.upper j - (fat : ℤ) - pitch < grid.upper j * pitch ∧
      grid.upper j * pitch + (fat : ℤ) ≤ B.upper j := by
    let x := B.upper j - (fat : ℤ)
    have hDiv := Int.mul_ediv_add_emod x pitch
    rw [mul_comm pitch (x / pitch)] at hDiv
    have hMod := Int.emod_nonneg x hp.ne'
    have hMod' := Int.emod_lt_of_pos x hp
    change B.upper j - (fat : ℤ) - pitch < (x / pitch) * pitch ∧ (x / pitch) * pitch + (fat : ℤ) ≤ B.upper j
    dsimp only [x] at hDiv hMod hMod' ⊢
    omega
  have hCapacity (j : Fin 3) : grid.lower j ≤ grid.upper j - (reserve j : ℤ) := by
    apply (Int.mul_le_mul_right hp).mp
    rw [sub_mul]
    have h := hWidth j
    change 2 * (fat : ℤ) + ((reserve j : ℤ) + 2) * pitch ≤ B.upper j - B.lower j at h
    rw [add_mul] at h
    have hLeft := (hL j).2
    have hRight := (hU j).1
    omega
  refine ⟨grid, fun j => ⟨(hL j).1, (hU j).2⟩, hCapacity, ?_⟩
  intro p hSite
  have hSiteL (j : Fin 3) : grid.lower j ≤ p j := by
    apply (Int.mul_le_mul_right hp).mp
    have hl := (hL j).2
    have h := (hSite j).1
    change B.lower j + (fat : ℤ) + pitch ≤ p j * pitch at h
    omega
  have hSiteU (j : Fin 3) : p j < grid.upper j - (reserve j : ℤ) := by
    apply (Int.mul_lt_mul_right hp).mp
    rw [sub_mul]
    have hu := (hU j).1
    have h := (hSite j).2
    change p j * pitch + 3 * (T : ℤ) + (fat : ℤ) + ((reserve j : ℤ) + 1) * pitch ≤ B.upper j at h
    rw [add_mul, one_mul] at h
    have ht := Int.natCast_nonneg T
    omega
  exact ⟨fun j => ⟨hSiteL j, (hSiteU j).trans_le (sub_le_self _ (Int.natCast_nonneg _))⟩, hSiteU⟩

end ContinuousRectangleTilings
