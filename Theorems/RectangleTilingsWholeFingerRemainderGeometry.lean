import Theorems.RectangleTilingsWholeWrapperCollectorGeometry
import Theorems.RectangleTilingsPrivateRemainderChart

/-! The native-free comb stays wholly inside the original-period middle. -/

set_option autoImplicit false
set_option maxHeartbeats 3000000
noncomputable section

namespace ContinuousRectangleTilings

theorem RawWholeFingerGeometry.remainder_inside_central {κ ι : Type} [Fintype κ]
    {mesh : ℕ+} {bound capDepth normalPeriod : ℕ} {ambient : HalfOpenLatticeBox 3}
    {physical room : κ → HalfOpenLatticeBox 3} {lo hi phase : ℤ}
    (G : RawWholeFingerGeometry mesh bound capDepth ambient physical room lo hi phase normalPeriod)
    {J : Finset ι} {R : ι → HalfOpenLatticeBox 3} {normal : ι → Fin 3} {own : κ → ι}
    {N rodCount gap margin length : ℕ} {q : κ → Site 2} {y : κ → ℤ} {level spineY : ℤ}
    (S : PrivateWrapper.SelectedPlacement J (nativeRoomBase room) R normal own
      (nativeRoomStart room) (nativeRoomHeight room) (RodPrivateColumns.transverse ambient) lo hi phase
      N rodCount mesh (wholeFingerWidth bound mesh capDepth) mesh gap margin length q y level spineY)
    (hLo : ambient.lower 0 ≤ lo) (hHi : hi ≤ ambient.upper 0) :
    PrivateWrapper.arena mesh (nativeRoomBase room) q y (nativeRoomStart room) (nativeRoomHeight room)
      level length (PrivateWrapper.leftEdge (RodPrivateColumns.transverse ambient) margin)
      (PrivateWrapper.rightEdge (RodPrivateColumns.transverse ambient) margin) spineY \
        Finset.univ.biUnion (PrivateWrapper.localArena mesh (nativeRoomBase room) q y
          (nativeRoomStart room) (nativeRoomHeight room)) ⊆ (ambient.axisSlab 0 lo hi).finsetCells := by
  classical
  have hLow (i : κ) : lo ≤ nativeRoomStart room i + (nativeRoomHeight room i : ℤ) := by
    rw [G.source_height_cast]
    change lo ≤ (room i).lower 0 + ((room i).upper 0 - (room i).lower 0)
    have hh := G.innerDepth i
    have hl := le_max_left lo ((room i).lower 0)
    have hu := min_le_right hi ((room i).upper 0)
    omega
  have hHigh (i : κ) : nativeRoomStart room i ≤ hi := by
    change (room i).lower 0 ≤ hi
    have hh := G.innerDepth i
    have hl := le_max_right lo ((room i).lower 0)
    have hu := min_le_left hi ((room i).upper 0)
    omega
  have hLowRead := PrivateWrapper.arena_lower_cap mesh (nativeRoomBase room) q y
    (nativeRoomStart room) (nativeRoomHeight room) level length
    (PrivateWrapper.leftEdge (RodPrivateColumns.transverse ambient) margin)
    (PrivateWrapper.rightEdge (RodPrivateColumns.transverse ambient) margin) spineY lo
    (fun i j => (G.inside i j.succ).2.1) S.sourceX (by have hh := S.commonLower; omega) hLow
  have hHighRead := PrivateWrapper.arena_upper_cap mesh (nativeRoomBase room) q y
    (nativeRoomStart room) (nativeRoomHeight room) level length
    (PrivateWrapper.leftEdge (RodPrivateColumns.transverse ambient) margin)
    (PrivateWrapper.rightEdge (RodPrivateColumns.transverse ambient) margin) spineY hi
    (fun i j => (G.inside i j.succ).2.1) S.sourceX (by have hh := S.commonUpper; omega) hHigh
  intro u hu
  obtain ⟨ha, hn⟩ := Finset.mem_sdiff.mp hu
  have hb := (ambient.mem_finsetCells_iff u).mp (G.selected_arena_inside S hLo hHi ha)
  have hl : lo ≤ u 0 := by
    by_contra! hh
    have hc := (Finset.mem_filter (p := fun v : Site 3 => v 0 < lo)).mpr ⟨ha, hh⟩
    rw [hLowRead] at hc
    obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hc
    exact hn (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, (Finset.mem_filter.mp hi).1⟩)
  have hh : u 0 < hi := by
    by_contra! hh
    have hc := (Finset.mem_filter (p := fun v : Site 3 => hi ≤ v 0)).mpr ⟨ha, hh⟩
    rw [hHighRead] at hc
    obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hc
    exact hn (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, (Finset.mem_filter.mp hi).1⟩)
  apply ((ambient.axisSlab 0 lo hi).mem_finsetCells_iff u).mpr
  refine Fin.cases ?_ (fun j => ?_)
  · exact ⟨hl, hh⟩
  · simpa [HalfOpenLatticeBox.axisSlab] using hb j.succ

end ContinuousRectangleTilings
