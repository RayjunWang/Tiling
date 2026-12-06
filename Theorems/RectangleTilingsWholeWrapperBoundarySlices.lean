import Theorems.RectangleTilingsStrictWholeFingerRooms
import Theorems.RectangleTilingsNativeDepartureInterior

/-! Whole native fingers have exact constant readback across their original cap slices. -/

set_option autoImplicit false
set_option maxHeartbeats 3500000
noncomputable section

namespace ContinuousRectangleTilings

variable {κ ι : Type} [Fintype κ]
  {mesh : ℕ+} {bound capDepth normalPeriod : ℕ} {ambient : HalfOpenLatticeBox 3}
  {physical room : κ → HalfOpenLatticeBox 3} {lo hi phase : ℤ}
  (G : RawWholeFingerGeometry mesh bound capDepth ambient physical room lo hi phase normalPeriod)
  {J : Finset ι} {R : ι → HalfOpenLatticeBox 3} {normal : ι → Fin 3} {own : κ → ι}
  {N rodCount gap margin length : ℕ} {q : κ → Site 2} {y : κ → ℤ} {level spineY : ℤ}
  (S : PrivateWrapper.SelectedPlacement J (nativeRoomBase room) R normal own
    (nativeRoomStart room) (nativeRoomHeight room) (RodPrivateColumns.transverse ambient) lo hi phase
    N rodCount mesh (wholeFingerWidth bound mesh capDepth) mesh gap margin length q y level spineY)

include G

theorem RawWholeFingerGeometry.mem_native_lower_boundary
    (hStrict : ∀ i, (physical i).lower 0 ≠ ambient.lower 0 → lo < (room i).lower 0)
    (i : κ) (u : Site 3) (hLo : ambient.lower 0 ≤ u 0) (hHi : u 0 < lo) :
    u ∈ PrivateWrapper.localArena mesh (nativeRoomBase room) q y (nativeRoomStart room) (nativeRoomHeight room) i ↔
      Function.update u 0 lo ∈ PrivateWrapper.localArena mesh (nativeRoomBase room) q y
        (nativeRoomStart room) (nativeRoomHeight room) i := by
  have hTrans : (fun j : Fin 2 => Function.update u 0 lo j.succ) = (fun j => u j.succ) := by
    funext j
    simp only [Function.update_of_ne (Fin.succ_ne_zero j)]
  rw [G.mem_native, G.mem_native, hTrans]
  simp only [Function.update_self]
  by_cases hc : (physical i).lower 0 = ambient.lower 0
  · have hLow : (room i).lower 0 = ambient.lower 0 := by
      have hc' := G.contains i 0
      have hi' := G.inside i 0
      omega
    have hHigh : lo < (room i).upper 0 := by
      have hh := G.innerDepth i
      have hp : (0 : ℤ) < mesh := Int.natCast_pos.mpr mesh.pos
      have hl := le_max_left lo ((room i).lower 0)
      have hu := min_le_right hi ((room i).upper 0)
      omega
    constructor <;> rintro ⟨_, _, ht⟩ <;> exact ⟨by omega, by omega, ht⟩
  · have hs := hStrict i hc
    constructor <;> rintro ⟨hl, _, _⟩ <;> omega

theorem RawWholeFingerGeometry.mem_native_upper_boundary
    (hStrict : ∀ i, (physical i).upper 0 ≠ ambient.upper 0 → (room i).upper 0 < hi)
    (i : κ) (u : Site 3) (hLo : hi ≤ u 0) (hHi : u 0 < ambient.upper 0) :
    u ∈ PrivateWrapper.localArena mesh (nativeRoomBase room) q y (nativeRoomStart room) (nativeRoomHeight room) i ↔
      Function.update u 0 (hi - 1) ∈ PrivateWrapper.localArena mesh (nativeRoomBase room) q y
        (nativeRoomStart room) (nativeRoomHeight room) i := by
  have hTrans : (fun j : Fin 2 => Function.update u 0 (hi - 1) j.succ) = (fun j => u j.succ) := by
    funext j
    simp only [Function.update_of_ne (Fin.succ_ne_zero j)]
  rw [G.mem_native, G.mem_native, hTrans]
  simp only [Function.update_self]
  by_cases hc : (physical i).upper 0 = ambient.upper 0
  · have hHigh : (room i).upper 0 = ambient.upper 0 := by
      have hc' := G.contains i 0
      have hi' := G.inside i 0
      omega
    have hLow : (room i).lower 0 < hi := by
      have hh := G.innerDepth i
      have hp : (0 : ℤ) < mesh := Int.natCast_pos.mpr mesh.pos
      have hl := le_max_right lo ((room i).lower 0)
      have hu := min_le_left hi ((room i).upper 0)
      omega
    constructor <;> rintro ⟨_, _, ht⟩ <;> exact ⟨by omega, by omega, ht⟩
  · have hs := hStrict i hc
    constructor <;> rintro ⟨_, hh, _⟩ <;> omega

include S

theorem RawWholeFingerGeometry.remainder_strict_normal
    (hMargin : 0 < margin) (u : Site 3)
    (hu : u ∈ PrivateWrapper.arena mesh (nativeRoomBase room) q y (nativeRoomStart room) (nativeRoomHeight room)
      level length (PrivateWrapper.leftEdge (RodPrivateColumns.transverse ambient) margin)
      (PrivateWrapper.rightEdge (RodPrivateColumns.transverse ambient) margin) spineY \
        Finset.univ.biUnion (PrivateWrapper.localArena mesh (nativeRoomBase room) q y
          (nativeRoomStart room) (nativeRoomHeight room))) :
    lo < u 0 ∧ u 0 + 1 < hi := by
  classical
  rw [S.arena_sdiff_native (fun i j => (G.inside i j.succ).2.1)] at hu
  obtain ⟨p, _, hp⟩ := Finset.mem_biUnion.mp hu
  have hLevel : lo < level := by
    have hm : (0 : ℤ) < margin := Int.natCast_pos.mpr hMargin
    have hh := S.commonLower
    omega
  have hFinish : level + (length : ℤ) < hi := by
    have hm : (0 : ℤ) < margin := Int.natCast_pos.mpr hMargin
    have hh := S.commonUpper
    omega
  cases p with
  | inl i =>
    have hp' : u ∈ (nativeDepartureColumn mesh room q level length i).finsetCells := hp
    have hn := ((nativeDepartureColumn mesh room q level length i).mem_finsetCells_iff u).mp hp' 0
    have hb := G.departure_strict_normal_bounds S hMargin i
    exact ⟨by omega, by omega⟩
  | inr p =>
    cases p with
    | inl i =>
      change u ∈ (tailPrismBox level length _).finsetCells at hp
      have hn := ((tailPrismBox level length _).mem_finsetCells_iff u).mp hp 0
      change level ≤ u 0 ∧ u 0 < level + (length : ℤ) at hn
      exact ⟨by omega, by omega⟩
    | inr z =>
      change u ∈ (tailPrismBox level length _).finsetCells at hp
      have hn := ((tailPrismBox level length _).mem_finsetCells_iff u).mp hp 0
      change level ≤ u 0 ∧ u 0 < level + (length : ℤ) at hn
      exact ⟨by omega, by omega⟩

theorem RawWholeFingerGeometry.mem_arena_iff_native_of_not_middle
    (hMargin : 0 < margin) (u : Site 3) (hNot : u 0 ≤ lo ∨ hi ≤ u 0 + 1) :
    u ∈ PrivateWrapper.arena mesh (nativeRoomBase room) q y (nativeRoomStart room) (nativeRoomHeight room)
      level length (PrivateWrapper.leftEdge (RodPrivateColumns.transverse ambient) margin)
      (PrivateWrapper.rightEdge (RodPrivateColumns.transverse ambient) margin) spineY ↔
    u ∈ Finset.univ.biUnion (PrivateWrapper.localArena mesh (nativeRoomBase room) q y
      (nativeRoomStart room) (nativeRoomHeight room)) := by
  classical
  constructor
  · intro hu
    by_contra hn
    have hb := G.remainder_strict_normal S hMargin u (Finset.mem_sdiff.mpr ⟨hu, hn⟩)
    rcases hNot with hh | hh <;> omega
  · intro hu
    obtain ⟨i, _, hu⟩ := Finset.mem_biUnion.mp hu
    exact PrivateWrapper.local_subset_arena mesh (nativeRoomBase room) q y (nativeRoomStart room)
      (nativeRoomHeight room) level length (PrivateWrapper.leftEdge (RodPrivateColumns.transverse ambient) margin)
      (PrivateWrapper.rightEdge (RodPrivateColumns.transverse ambient) margin) spineY
      (fun i j => (G.inside i j.succ).2.1) S.sourceX i hu

theorem RawWholeFingerGeometry.mem_arena_lower_boundary
    (hStrict : ∀ i, (physical i).lower 0 ≠ ambient.lower 0 → lo < (room i).lower 0)
    (hMargin : 0 < margin) (u : Site 3) (hLo : ambient.lower 0 ≤ u 0) (hHi : u 0 < lo) :
    u ∈ PrivateWrapper.arena mesh (nativeRoomBase room) q y (nativeRoomStart room) (nativeRoomHeight room)
      level length (PrivateWrapper.leftEdge (RodPrivateColumns.transverse ambient) margin)
      (PrivateWrapper.rightEdge (RodPrivateColumns.transverse ambient) margin) spineY ↔
    Function.update u 0 lo ∈ PrivateWrapper.arena mesh (nativeRoomBase room) q y (nativeRoomStart room) (nativeRoomHeight room)
      level length (PrivateWrapper.leftEdge (RodPrivateColumns.transverse ambient) margin)
      (PrivateWrapper.rightEdge (RodPrivateColumns.transverse ambient) margin) spineY := by
  classical
  rw [G.mem_arena_iff_native_of_not_middle S hMargin u (Or.inl hHi.le),
    G.mem_arena_iff_native_of_not_middle S hMargin (Function.update u 0 lo) (Or.inl (by simp))]
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
  exact exists_congr fun i => G.mem_native_lower_boundary hStrict i u hLo hHi

theorem RawWholeFingerGeometry.mem_arena_upper_boundary
    (hStrict : ∀ i, (physical i).upper 0 ≠ ambient.upper 0 → (room i).upper 0 < hi)
    (hMargin : 0 < margin) (u : Site 3) (hLo : hi ≤ u 0) (hHi : u 0 < ambient.upper 0) :
    u ∈ PrivateWrapper.arena mesh (nativeRoomBase room) q y (nativeRoomStart room) (nativeRoomHeight room)
      level length (PrivateWrapper.leftEdge (RodPrivateColumns.transverse ambient) margin)
      (PrivateWrapper.rightEdge (RodPrivateColumns.transverse ambient) margin) spineY ↔
    Function.update u 0 (hi - 1) ∈ PrivateWrapper.arena mesh (nativeRoomBase room) q y (nativeRoomStart room) (nativeRoomHeight room)
      level length (PrivateWrapper.leftEdge (RodPrivateColumns.transverse ambient) margin)
      (PrivateWrapper.rightEdge (RodPrivateColumns.transverse ambient) margin) spineY := by
  classical
  rw [G.mem_arena_iff_native_of_not_middle S hMargin u (Or.inr (by omega)),
    G.mem_arena_iff_native_of_not_middle S hMargin (Function.update u 0 (hi - 1)) (Or.inr (by simp))]
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
  exact exists_congr fun i => G.mem_native_upper_boundary hStrict i u hLo hHi
end ContinuousRectangleTilings
