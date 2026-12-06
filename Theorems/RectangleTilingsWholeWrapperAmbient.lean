import Theorems.RectangleTilingsWholeWrapperReadback

/-! The selected whole wrapper lies in its literal ambient box. -/

set_option autoImplicit false
set_option maxHeartbeats 3500000
noncomputable section

namespace ContinuousRectangleTilings

open SparseDetours TerminalEscapes TerminalEscapePartition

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

theorem RawWholeFingerGeometry.selected_arena_inside
    (hLo : ambient.lower 0 ≤ lo) (hHi : hi ≤ ambient.upper 0) :
    PrivateWrapper.arena mesh (nativeRoomBase room) q y (nativeRoomStart room) (nativeRoomHeight room)
      level length (PrivateWrapper.leftEdge (RodPrivateColumns.transverse ambient) margin)
      (PrivateWrapper.rightEdge (RodPrivateColumns.transverse ambient) margin) spineY ⊆ ambient.finsetCells := by
  classical
  let T := nativeRoomBase room
  let start := nativeRoomStart room
  let height := nativeRoomHeight room
  let left := PrivateWrapper.leftEdge (RodPrivateColumns.transverse ambient) margin
  let right := PrivateWrapper.rightEdge (RodPrivateColumns.transverse ambient) margin
  have hLevel : ambient.lower 0 ≤ level := by have hh := S.commonLower; omega
  have hFinish : level + (length : ℤ) ≤ ambient.upper 0 := by have hh := S.commonUpper; omega
  have hEnds (i : κ) : start i + (height i : ℤ) = (room i).upper 0 := by
    change nativeRoomStart room i + (nativeRoomHeight room i : ℤ) = _
    rw [G.source_height_cast]
    dsimp [nativeRoomStart]
    omega
  have hQ (i : κ) (j : Fin 2) : ambient.lower j.succ ≤ q i j ∧
      q i j + (mesh : ℤ) ≤ ambient.upper j.succ := by
    have hh := S.native.columns i (Finset.mem_univ _) j
    change ambient.lower j.succ + (margin : ℤ) ≤ q i j ∧
      q i j + (mesh : ℤ) + margin ≤ ambient.upper j.succ ∧ _ at hh
    omega
  have hSpine : ambient.lower 2 ≤ spineY ∧ spineY + (mesh : ℤ) ≤ ambient.upper 2 := by
    have hl := S.spineLower
    have hu := S.spineUpper
    change ambient.lower 2 + (margin : ℤ) ≤ spineY at hl
    change spineY + (mesh : ℤ) + margin ≤ ambient.upper 2 at hu
    omega
  have hNative (i : κ) : PrivateWrapper.localArena mesh T q y start height i ⊆ ambient.finsetCells := by
    intro u hu
    obtain ⟨k, hk⟩ := PrivateWrapper.localArena_mem_piece mesh T q y start height i hu
    rw [← tailPrismCells_box] at hk
    obtain ⟨hl, hu, hp⟩ := (mem_tailPrismCells _ _ _ u).mp hk
    have hp' := ((piece mesh (T i) (q i) (y i) k).mem_finsetCells_iff _).mp hp
    apply (ambient.mem_finsetCells_iff u).mpr
    refine Fin.cases ?_ (fun j => ?_)
    · have hi := G.inside i 0
      rw [hEnds i] at hu
      change (room i).lower 0 ≤ u 0 at hl
      exact ⟨hi.1.trans hl, hu.trans_le hi.2.2⟩
    · have hi := S.native.escape.inside i (Finset.mem_univ _) k j
      change ambient.lower j.succ ≤ (piece mesh (T i) (q i) (y i) k).lower j ∧
        (piece mesh (T i) (q i) (y i) k).upper j ≤ ambient.upper j.succ at hi
      exact ⟨hi.1.trans (hp' j).1, (hp' j).2.trans_le hi.2⟩
  intro u hu
  rw [PrivateWrapper.arena_eq _ _ _ _ _ _ _ _ _ _ _
    (fun i j => (G.inside i j.succ).2.1) S.sourceX] at hu
  rcases Finset.mem_union.mp hu with hu | hu
  · obtain ⟨v, _, hv⟩ := Finset.mem_biUnion.mp hu
    cases v with
    | inl i =>
      change u ∈ (tailPrismBox (PrivateWrapper.columnStart start level i)
        (PrivateWrapper.columnHeight start height level length i) (square mesh (q i))).finsetCells at hv
      rw [← tailPrismCells_box] at hv
      obtain ⟨hl, hu, hp⟩ := (mem_tailPrismCells _ _ _ u).mp hv
      have hp' := ((square mesh (q i)).mem_finsetCells_iff _).mp hp
      apply (ambient.mem_finsetCells_iff u).mpr
      refine Fin.cases ?_ (fun j => ?_)
      · have hi := G.inside i 0
        change min ((room i).lower 0) level ≤ u 0 at hl
        rw [PrivateWrapper.columnHeight_cast] at hu
        change u 0 < PrivateWrapper.columnStart start level i +
          (max (start i + (height i : ℤ)) (level + (length : ℤ)) - PrivateWrapper.columnStart start level i) at hu
        rw [hEnds i] at hu
        omega
      · have hh := hp' j
        change q i j ≤ u j.succ ∧ u j.succ < q i j + (mesh : ℤ) at hh
        exact ⟨(hQ i j).1.trans hh.1, hh.2.trans_le (hQ i j).2⟩
    | inr v =>
      cases v with
      | inl i =>
        change u ∈ (tailPrismBox level length (PrivateColumnComb.stem mesh (q i) spineY)).finsetCells at hv
        rw [← tailPrismCells_box] at hv
        obtain ⟨hl, hu, hp⟩ := (mem_tailPrismCells _ _ _ u).mp hv
        have hp' := ((PrivateColumnComb.stem mesh (q i) spineY).mem_finsetCells_iff _).mp hp
        apply (ambient.mem_finsetCells_iff u).mpr
        refine Fin.cases ⟨hLevel.trans hl, hu.trans_le hFinish⟩ (fun j => ?_)
        fin_cases j
        · have hh := PrivateColumnComb.stem_xbounds mesh (q i) spineY _ hp
          exact ⟨(hQ i 0).1.trans hh.1, hh.2.trans_le (hQ i 0).2⟩
        · have hh := hp' 1
          change ambient.lower 2 ≤ u 2 ∧ u 2 < ambient.upper 2
          by_cases hb : q i 1 + (mesh : ℤ) ≤ spineY
          · simp only [PrivateColumnComb.stem, if_pos hb, rectangle, Matrix.cons_val_one,
              Matrix.cons_val_zero] at hh
            have hq := hQ i 1
            change q i 1 + (mesh : ℤ) ≤ u 2 ∧ u 2 < spineY at hh
            change ambient.lower 2 ≤ q i 1 ∧ q i 1 + (mesh : ℤ) ≤ ambient.upper 2 at hq
            exact ⟨by omega, by omega⟩
          · simp only [PrivateColumnComb.stem, if_neg hb, rectangle, Matrix.cons_val_one,
              Matrix.cons_val_zero] at hh
            have hq := hQ i 1
            change spineY + (mesh : ℤ) ≤ u 2 ∧ u 2 < q i 1 at hh
            change ambient.lower 2 ≤ q i 1 ∧ q i 1 + (mesh : ℤ) ≤ ambient.upper 2 at hq
            exact ⟨by omega, by omega⟩
      | inr v =>
        change u ∈ (tailPrismBox level length (PrivateColumnComb.spine mesh left right spineY)).finsetCells at hv
        rw [← tailPrismCells_box] at hv
        obtain ⟨hl, hu, hp⟩ := (mem_tailPrismCells _ _ _ u).mp hv
        have hp' := ((PrivateColumnComb.spine mesh left right spineY).mem_finsetCells_iff _).mp hp
        apply (ambient.mem_finsetCells_iff u).mpr
        refine Fin.cases ⟨hLevel.trans hl, hu.trans_le hFinish⟩ (fun j => ?_)
        fin_cases j
        · have hh := hp' 0
          change ambient.lower 1 ≤ u 1 ∧ u 1 < ambient.upper 1
          change ambient.lower 1 + (margin : ℤ) ≤ u 1 ∧ u 1 < ambient.upper 1 - margin at hh
          exact ⟨by omega, by omega⟩
        · have hh := hp' 1
          change ambient.lower 2 ≤ u 2 ∧ u 2 < ambient.upper 2
          change spineY ≤ u 2 ∧ u 2 < spineY + (mesh : ℤ) at hh
          exact ⟨hSpine.1.trans hh.1, hh.2.trans_le hSpine.2⟩
  · obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hu
    exact hNative i hi

end ContinuousRectangleTilings
