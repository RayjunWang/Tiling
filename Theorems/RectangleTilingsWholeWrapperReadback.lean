import Theorems.RectangleTilingsWholeFingerMiddleCharge

/-! Exact whole-wrapper readback at the two normal caps. -/

set_option autoImplicit false
set_option maxHeartbeats 3000000
noncomputable section

namespace ContinuousRectangleTilings

open SparseDetours TerminalEscapes

namespace PrivateWrapper

theorem arena_lower_cap {κ : Type} [Fintype κ]
    (a : ℕ) (T : κ → HalfOpenLatticeBox 2) (q : κ → Site 2)
    (y start : κ → ℤ) (height : κ → ℕ) (level : ℤ) (length : ℕ)
    (left right spineY lo : ℤ)
    (hT : ∀ i j, (T i).lower j ≤ (T i).upper j)
    (hX : ∀ i, (T i).upper 0 ≤ q i 0 ∨ q i 0 + (a : ℤ) ≤ (T i).lower 0)
    (hLevel : lo ≤ level) (hSource : ∀ i, lo ≤ start i + (height i : ℤ)) :
    (arena a T q y start height level length left right spineY).filter (fun u => u 0 < lo) =
      Finset.univ.biUnion (fun i =>
        (localArena a T q y start height i).filter fun u => u 0 < lo) := by
  classical
  rw [arena_eq a T q y start height level length left right spineY hT hX]
  ext u
  constructor
  · intro hu
    obtain ⟨hu, hCap⟩ := Finset.mem_filter.mp hu
    rcases Finset.mem_union.mp hu with hu | hu
    · obtain ⟨v, _, hv⟩ := Finset.mem_biUnion.mp hu
      cases v with
      | inl i =>
        change u ∈ (tailPrismBox (columnStart start level i)
          (columnHeight start height level length i) (square a (q i))).finsetCells at hv
        rw [← tailPrismCells_box] at hv
        obtain ⟨hl, _, hp⟩ := (mem_tailPrismCells _ _ _ u).mp hv
        have hs : start i ≤ u 0 := by
          change min (start i) level ≤ u 0 at hl
          omega
        exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, Finset.mem_filter.mpr
          ⟨(mem_tailPrismCells _ _ _ u).mpr ⟨hs, hCap.trans_le (hSource i),
            piece_subset_cells a (T i) (q i) (y i) 2 (target_mem a (T i) (q i) (y i) hp)⟩, hCap⟩⟩
      | inr v =>
        cases v with
        | inl i =>
          change u ∈ (tailPrismBox level length (PrivateColumnComb.stem a (q i) spineY)).finsetCells at hv
          rw [← tailPrismCells_box] at hv
          have hh := (mem_tailPrismCells _ _ _ u).mp hv
          omega
        | inr v =>
          change u ∈ (tailPrismBox level length (PrivateColumnComb.spine a left right spineY)).finsetCells at hv
          rw [← tailPrismCells_box] at hv
          have hh := (mem_tailPrismCells _ _ _ u).mp hv
          omega
    · obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hu
      exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, Finset.mem_filter.mpr ⟨hi, hCap⟩⟩
  · intro hu
    obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hu
    obtain ⟨hi, hCap⟩ := Finset.mem_filter.mp hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_union_right _
      (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hi⟩), hCap⟩

theorem arena_upper_cap {κ : Type} [Fintype κ]
    (a : ℕ) (T : κ → HalfOpenLatticeBox 2) (q : κ → Site 2)
    (y start : κ → ℤ) (height : κ → ℕ) (level : ℤ) (length : ℕ)
    (left right spineY hi : ℤ)
    (hT : ∀ i j, (T i).lower j ≤ (T i).upper j)
    (hX : ∀ i, (T i).upper 0 ≤ q i 0 ∨ q i 0 + (a : ℤ) ≤ (T i).lower 0)
    (hFinish : level + (length : ℤ) ≤ hi) (hSource : ∀ i, start i ≤ hi) :
    (arena a T q y start height level length left right spineY).filter (fun u => hi ≤ u 0) =
      Finset.univ.biUnion (fun i =>
        (localArena a T q y start height i).filter fun u => hi ≤ u 0) := by
  classical
  rw [arena_eq a T q y start height level length left right spineY hT hX]
  ext u
  constructor
  · intro hu
    obtain ⟨hu, hCap⟩ := Finset.mem_filter.mp hu
    rcases Finset.mem_union.mp hu with hu | hu
    · obtain ⟨v, _, hv⟩ := Finset.mem_biUnion.mp hu
      cases v with
      | inl i =>
        change u ∈ (tailPrismBox (columnStart start level i)
          (columnHeight start height level length i) (square a (q i))).finsetCells at hv
        rw [← tailPrismCells_box] at hv
        obtain ⟨_, hu, hp⟩ := (mem_tailPrismCells _ _ _ u).mp hv
        rw [columnHeight_cast] at hu
        have he : u 0 < start i + (height i : ℤ) := by
          dsimp [columnFinish] at hu
          omega
        exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, Finset.mem_filter.mpr
          ⟨(mem_tailPrismCells _ _ _ u).mpr ⟨(hSource i).trans hCap, he,
            piece_subset_cells a (T i) (q i) (y i) 2 (target_mem a (T i) (q i) (y i) hp)⟩, hCap⟩⟩
      | inr v =>
        cases v with
        | inl i =>
          change u ∈ (tailPrismBox level length (PrivateColumnComb.stem a (q i) spineY)).finsetCells at hv
          rw [← tailPrismCells_box] at hv
          have hh := (mem_tailPrismCells _ _ _ u).mp hv
          omega
        | inr v =>
          change u ∈ (tailPrismBox level length (PrivateColumnComb.spine a left right spineY)).finsetCells at hv
          rw [← tailPrismCells_box] at hv
          have hh := (mem_tailPrismCells _ _ _ u).mp hv
          omega
    · obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hu
      exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, Finset.mem_filter.mpr ⟨hi, hCap⟩⟩
  · intro hu
    obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hu
    obtain ⟨hi, hCap⟩ := Finset.mem_filter.mp hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_union_right _
      (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hi⟩), hCap⟩

end PrivateWrapper

section Selected

variable {κ ι : Type} [Fintype κ]
  {mesh : ℕ+} {bound capDepth normalPeriod : ℕ} {ambient : HalfOpenLatticeBox 3}
  {physical room : κ → HalfOpenLatticeBox 3} {lo hi phase : ℤ}
  (G : RawWholeFingerGeometry mesh bound capDepth ambient physical room lo hi phase normalPeriod)
  {J : Finset ι} {R : ι → HalfOpenLatticeBox 3} {normal : ι → Fin 3} {own : κ → ι}
  {N K gap margin length : ℕ} {q : κ → Site 2} {y : κ → ℤ} {level spineY : ℤ}
  (S : PrivateWrapper.SelectedPlacement J (nativeRoomBase room) R normal own
    (nativeRoomStart room) (nativeRoomHeight room) (RodPrivateColumns.transverse ambient) lo hi phase
    N K mesh (wholeFingerWidth bound mesh capDepth) mesh gap margin length q y level spineY)

include G S

theorem RawWholeFingerGeometry.selected_lower_cap (hLo : ambient.lower 0 ≤ lo) :
    (PrivateWrapper.arena mesh (nativeRoomBase room) q y (nativeRoomStart room) (nativeRoomHeight room)
      level length (PrivateWrapper.leftEdge (RodPrivateColumns.transverse ambient) margin)
      (PrivateWrapper.rightEdge (RodPrivateColumns.transverse ambient) margin) spineY).filter
        (fun u => u 0 < lo) =
      Finset.univ.biUnion (fun i => if (physical i).lower 0 = ambient.lower 0 then
        tailPrismCells (ambient.lower 0) (lo - ambient.lower 0).toNat
          (cells mesh (nativeRoomBase room i) (q i) (y i)) else ∅) := by
  classical
  rw [PrivateWrapper.arena_lower_cap _ _ _ _ _ _ _ _ _ _ _ _
    (fun i j => (G.inside i j.succ).2.1) S.sourceX
    (by have hh := S.commonLower; omega) (fun i => ?_)]
  · apply Finset.biUnion_congr rfl
    intro i _
    exact G.lower_cap_native mesh.pos hLo mesh q y i
  · rw [G.source_height_cast]
    change lo ≤ (room i).lower 0 + ((room i).upper 0 - (room i).lower 0)
    have hh := G.innerDepth i
    have hl := le_max_left lo ((room i).lower 0)
    have hu := min_le_right hi ((room i).upper 0)
    omega

theorem RawWholeFingerGeometry.selected_upper_cap (hHi : hi ≤ ambient.upper 0) :
    (PrivateWrapper.arena mesh (nativeRoomBase room) q y (nativeRoomStart room) (nativeRoomHeight room)
      level length (PrivateWrapper.leftEdge (RodPrivateColumns.transverse ambient) margin)
      (PrivateWrapper.rightEdge (RodPrivateColumns.transverse ambient) margin) spineY).filter
        (fun u => hi ≤ u 0) =
      Finset.univ.biUnion (fun i => if (physical i).upper 0 = ambient.upper 0 then
        tailPrismCells hi (ambient.upper 0 - hi).toNat
          (cells mesh (nativeRoomBase room i) (q i) (y i)) else ∅) := by
  classical
  rw [PrivateWrapper.arena_upper_cap _ _ _ _ _ _ _ _ _ _ _ _
    (fun i j => (G.inside i j.succ).2.1) S.sourceX
    (by have hh := S.commonUpper; omega) (fun i => ?_)]
  · apply Finset.biUnion_congr rfl
    intro i _
    exact G.upper_cap_native mesh.pos hHi mesh q y i
  · change (room i).lower 0 ≤ hi
    have hh := G.innerDepth i
    have hl := le_max_right lo ((room i).lower 0)
    have hu := min_le_left hi ((room i).upper 0)
    omega

theorem RawWholeFingerGeometry.physical_subset_selected_arena :
    Finset.univ.biUnion (fun i => (physical i).finsetCells) ⊆
      PrivateWrapper.arena mesh (nativeRoomBase room) q y (nativeRoomStart room) (nativeRoomHeight room)
        level length (PrivateWrapper.leftEdge (RodPrivateColumns.transverse ambient) margin)
        (PrivateWrapper.rightEdge (RodPrivateColumns.transverse ambient) margin) spineY := by
  classical
  intro u hu
  obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hu
  exact PrivateWrapper.local_subset_arena _ _ _ _ _ _ _ _ _ _ _
    (fun i j => (G.inside i j.succ).2.1) S.sourceX i
    (G.physical_subset_native mesh q y i hi)

end Selected

end ContinuousRectangleTilings
