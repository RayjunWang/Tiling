import Theorems.RectangleTilingsRawWholeFingerPlacement

/-! Literal cap intersections of selected whole stationary fingers. -/

set_option autoImplicit false
set_option maxHeartbeats 2500000
noncomputable section

namespace ContinuousRectangleTilings

open SparseDetours TerminalEscapes

variable {κ : Type} {mesh bound capDepth normalPeriod : ℕ} {ambient : HalfOpenLatticeBox 3}
  {physical room : κ → HalfOpenLatticeBox 3} {lo hi phase : ℤ}
  (G : RawWholeFingerGeometry mesh bound capDepth ambient physical room lo hi phase normalPeriod)

include G

theorem RawWholeFingerGeometry.source_height_cast (i : κ) :
    (nativeRoomHeight room i : ℤ) = (room i).upper 0 - (room i).lower 0 :=
  Int.toNat_of_nonneg (sub_nonneg.mpr (G.inside i 0).2.1)

theorem RawWholeFingerGeometry.mem_native (a : ℕ) (q : κ → Site 2) (y : κ → ℤ) (i : κ) (u : Site 3) :
    u ∈ PrivateWrapper.localArena a (nativeRoomBase room) q y (nativeRoomStart room) (nativeRoomHeight room) i ↔
      (room i).lower 0 ≤ u 0 ∧ u 0 < (room i).upper 0 ∧
        (fun j => u j.succ) ∈ cells a (nativeRoomBase room i) (q i) (y i) := by
  rw [PrivateWrapper.localArena, mem_tailPrismCells, G.source_height_cast]
  simp only [nativeRoomStart]
  constructor <;> rintro ⟨hl, hu, hp⟩ <;> exact ⟨hl, by omega, hp⟩

theorem RawWholeFingerGeometry.physical_subset_native (a : ℕ) (q : κ → Site 2) (y : κ → ℤ) (i : κ) :
    (physical i).finsetCells ⊆ PrivateWrapper.localArena a (nativeRoomBase room) q y
      (nativeRoomStart room) (nativeRoomHeight room) i := by
  apply native_port_subset_localArena a (nativeRoomBase room) q y (nativeRoomStart room) (nativeRoomHeight room)
    physical ?_ i
  intro k
  rw [nativeRoom_prism_eq room (fun k => (G.inside k 0).2.1) k]
  exact G.contains k

theorem RawWholeFingerGeometry.lower_cap_native (hMesh : 0 < mesh) (hLo : ambient.lower 0 ≤ lo)
    (a : ℕ) (q : κ → Site 2) (y : κ → ℤ) (i : κ) :
    (PrivateWrapper.localArena a (nativeRoomBase room) q y (nativeRoomStart room) (nativeRoomHeight room) i).filter
      (fun u => u 0 < lo) =
      if (physical i).lower 0 = ambient.lower 0 then
        tailPrismCells (ambient.lower 0) (lo - ambient.lower 0).toNat
          (cells a (nativeRoomBase room i) (q i) (y i)) else ∅ := by
  classical
  have hm : (0 : ℤ) < mesh := Int.natCast_pos.mpr hMesh
  have hSourceHigh : lo < (room i).upper 0 := by
    have hh := G.innerDepth i
    have hl := le_max_left lo ((room i).lower 0)
    have hu := min_le_right hi ((room i).upper 0)
    omega
  have hLen : ((lo - ambient.lower 0).toNat : ℤ) = lo - ambient.lower 0 :=
    Int.toNat_of_nonneg (sub_nonneg.mpr hLo)
  by_cases h : (physical i).lower 0 = ambient.lower 0
  · have hSourceLow : (room i).lower 0 = ambient.lower 0 := by
      have hh := G.contains i 0
      have hi := G.inside i 0
      omega
    ext u
    simp only [Finset.mem_filter, G.mem_native, if_pos h, mem_tailPrismCells, hLen]
    constructor
    · rintro ⟨⟨hl, hu, hp⟩, hc⟩
      exact ⟨by omega, by omega, hp⟩
    · rintro ⟨hl, hu, hp⟩
      exact ⟨⟨by omega, by omega, hp⟩, by omega⟩
  · have hSourceLow : lo ≤ (room i).lower 0 :=
      le_of_not_gt (fun hh => h ((G.lowerCap i).mp hh).1)
    ext u
    simp only [Finset.mem_filter, G.mem_native, if_neg h, Finset.notMem_empty, iff_false]
    rintro ⟨⟨hl, _, _⟩, hc⟩
    omega

theorem RawWholeFingerGeometry.upper_cap_native (hMesh : 0 < mesh) (hHi : hi ≤ ambient.upper 0)
    (a : ℕ) (q : κ → Site 2) (y : κ → ℤ) (i : κ) :
    (PrivateWrapper.localArena a (nativeRoomBase room) q y (nativeRoomStart room) (nativeRoomHeight room) i).filter
      (fun u => hi ≤ u 0) =
      if (physical i).upper 0 = ambient.upper 0 then
        tailPrismCells hi (ambient.upper 0 - hi).toNat
          (cells a (nativeRoomBase room i) (q i) (y i)) else ∅ := by
  classical
  have hm : (0 : ℤ) < mesh := Int.natCast_pos.mpr hMesh
  have hSourceLow : (room i).lower 0 < hi := by
    have hh := G.innerDepth i
    have hl := le_max_right lo ((room i).lower 0)
    have hu := min_le_left hi ((room i).upper 0)
    omega
  have hLen : ((ambient.upper 0 - hi).toNat : ℤ) = ambient.upper 0 - hi :=
    Int.toNat_of_nonneg (sub_nonneg.mpr hHi)
  by_cases h : (physical i).upper 0 = ambient.upper 0
  · have hSourceHigh : (room i).upper 0 = ambient.upper 0 := by
      have hh := G.contains i 0
      have hi := G.inside i 0
      omega
    ext u
    simp only [Finset.mem_filter, G.mem_native, if_pos h, mem_tailPrismCells, hLen]
    constructor
    · rintro ⟨⟨hl, hu, hp⟩, hc⟩
      exact ⟨by omega, by omega, hp⟩
    · rintro ⟨hl, hu, hp⟩
      exact ⟨⟨by omega, by omega, hp⟩, hl⟩
  · have hSourceHigh : (room i).upper 0 ≤ hi :=
      le_of_not_gt (fun hh => h ((G.upperCap i).mp hh).1)
    ext u
    simp only [Finset.mem_filter, G.mem_native, if_neg h, Finset.notMem_empty, iff_false]
    rintro ⟨⟨_, hu, _⟩, hc⟩
    omega

end ContinuousRectangleTilings
