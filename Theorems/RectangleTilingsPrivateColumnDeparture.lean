import Theorems.RectangleTilingsSelectedWrapperGeometry

/-! Remove native rooms from private columns at their literal departure faces. -/

set_option autoImplicit false
set_option maxHeartbeats 3000000
noncomputable section

namespace ContinuousRectangleTilings.PrivateWrapper

open SparseDetours TerminalEscapes

def departure (start : ℤ) (height : ℕ) (level : ℤ) (length : ℕ) : ℤ :=
  if level + (length : ℤ) ≤ start then start else start + height

theorem column_sdiff_native (a : ℕ) (q : Site 2) (start level : ℤ) (height length : ℕ)
    (hNormal : level + (length : ℤ) ≤ start ∨ start + (height : ℤ) ≤ level) :
    (tailPrismBox (columnStart (fun _ : Unit => start) level ())
      (columnHeight (fun _ : Unit => start) (fun _ => height) level length ()) (square a q)).finsetCells \
      (tailPrismBox start height (square a q)).finsetCells =
    (tailPrismBox (columnStart (fun _ : Unit => departure start height level length) level ())
      (columnHeight (fun _ : Unit => departure start height level length) (fun _ => 0) level length ())
      (square a q)).finsetCells := by
  classical
  ext u
  simp only [Finset.mem_sdiff, ← tailPrismCells_box, mem_tailPrismCells, columnHeight_cast]
  simp only [columnStart, columnFinish, Pi.zero_apply, Nat.cast_zero, add_zero]
  rcases hNormal with hBelow | hAbove
  · rw [departure, if_pos hBelow]
    have h1 : level ≤ start := by omega
    have h2 : level + (length : ℤ) ≤ start + (height : ℤ) := by omega
    rw [min_eq_right h1, max_eq_left h2, max_eq_left hBelow]
    constructor
    · rintro ⟨⟨hl, hu, hp⟩, hn⟩
      have hlt : u 0 < start := by
        by_contra! hs
        exact hn ⟨hs, by omega, hp⟩
      exact ⟨hl, by omega, hp⟩
    · rintro ⟨hl, hu, hp⟩
      exact ⟨⟨hl, by omega, hp⟩, by rintro ⟨hs, _, _⟩; omega⟩
  · by_cases hBelow : level + (length : ℤ) ≤ start
    · have he : start = level ∧ height = 0 ∧ length = 0 := by omega
      rcases he with ⟨rfl, rfl, rfl⟩
      simp [departure]
      omega
    · rw [departure, if_neg hBelow]
      have h1 : start ≤ level := by omega
      have h2 : start + (height : ℤ) ≤ level + (length : ℤ) := by omega
      rw [min_eq_left h1, max_eq_right h2, min_eq_left hAbove]
      constructor
      · rintro ⟨⟨hl, hu, hp⟩, hn⟩
        have hge : start + (height : ℤ) ≤ u 0 := by
          by_contra! hs
          exact hn ⟨hl, hs, hp⟩
        exact ⟨hge, by omega, hp⟩
      · rintro ⟨hl, hu, hp⟩
        exact ⟨⟨by omega, by omega, hp⟩, by rintro ⟨_, hs, _⟩; omega⟩

theorem departure_column_contains_common (start level : ℤ) (height length : ℕ) :
    columnStart (fun _ : Unit => departure start height level length) level () ≤ level ∧
      level + (length : ℤ) ≤
        columnStart (fun _ : Unit => departure start height level length) level () +
          columnHeight (fun _ : Unit => departure start height level length) (fun _ => 0) level length () :=
  column_contains_common _ _ _ _ _

theorem native_inter_column {κ : Type} (a : ℕ) (T : κ → HalfOpenLatticeBox 2)
    (q : κ → Site 2) (y start : κ → ℤ) (height : κ → ℕ)
    (level : ℤ) (length : ℕ) (left right spineY : ℤ) (i : κ) :
    localArena a T q y start height i ∩
      (coreCell a q start height level length left right spineY (.inl i)).finsetCells =
      (tailPrismBox (start i) (height i) (square a (q i))).finsetCells := by
  classical
  ext u
  constructor
  · intro hu
    obtain ⟨hn, hc⟩ := Finset.mem_inter.mp hu
    obtain ⟨hl, hh, _⟩ := (mem_tailPrismCells _ _ _ u).mp hn
    change u ∈ (tailPrismBox (columnStart start level i) (columnHeight start height level length i)
      (square a (q i))).finsetCells at hc
    rw [← tailPrismCells_box] at hc ⊢
    exact (mem_tailPrismCells _ _ _ u).mpr ⟨hl, hh, ((mem_tailPrismCells _ _ _ u).mp hc).2.2⟩
  · intro hu
    refine Finset.mem_inter.mpr ⟨?_, native_q_subset_column a q start height level length left right spineY i hu⟩
    rw [← tailPrismCells_box] at hu
    obtain ⟨hl, hh, hp⟩ := (mem_tailPrismCells _ _ _ u).mp hu
    exact (mem_tailPrismCells _ _ _ u).mpr ⟨hl, hh,
      piece_subset_cells a (T i) (q i) (y i) 2 (target_mem a (T i) (q i) (y i) hp)⟩

theorem SelectedPlacement.arena_sdiff_native {κ ι : Type} [Fintype κ]
    {J : Finset ι} {T : κ → HalfOpenLatticeBox 2} {R : ι → HalfOpenLatticeBox 3}
    {normal : ι → Fin 3} {own : κ → ι} {start : κ → ℤ} {height : κ → ℕ}
    {B : HalfOpenLatticeBox 2} {lower upper phase : ℤ} {N K M width a gap margin length : ℕ}
    {q : κ → Site 2} {y : κ → ℤ} {level spineY : ℤ}
    (S : SelectedPlacement J T R normal own start height B lower upper phase
      N K M width a gap margin length q y level spineY)
    (hT : ∀ i j, (T i).lower j ≤ (T i).upper j) :
    arena a T q y start height level length (leftEdge B margin) (rightEdge B margin) spineY \
      Finset.univ.biUnion (localArena a T q y start height) =
    coreArena a q (fun i => departure (start i) (height i) level length) (fun _ => 0)
      level length (leftEdge B margin) (rightEdge B margin) spineY := by
  classical
  let native := Finset.univ.biUnion (localArena a T q y start height)
  have hSide (F : HalfOpenLatticeBox 2) : Disjoint (tailPrismBox level length F).finsetCells native := by
    apply Finset.disjoint_left.mpr
    intro u hu hn
    rw [← tailPrismCells_box] at hu
    obtain ⟨hl, hh, _⟩ := (mem_tailPrismCells _ _ _ u).mp hu
    obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hn
    obtain ⟨hs, he, _⟩ := (mem_tailPrismCells _ _ _ u).mp hi
    rcases S.commonNative i with hc | hc <;> omega
  have hCell (v : PrivateColumnComb.Index κ) :
      (coreCell a q start height level length (leftEdge B margin) (rightEdge B margin) spineY v).finsetCells \ native =
      (coreCell a q (fun i => departure (start i) (height i) level length) (fun _ => 0)
        level length (leftEdge B margin) (rightEdge B margin) spineY v).finsetCells := by
    cases v with
    | inl i =>
      let C := coreCell a q start height level length (leftEdge B margin) (rightEdge B margin) spineY (.inl i)
      let Q := (tailPrismBox (start i) (height i) (square a (q i))).finsetCells
      have hOwn : localArena a T q y start height i ∩ C.finsetCells = Q :=
        native_inter_column a T q y start height level length (leftEdge B margin) (rightEdge B margin) spineY i
      have hInter : C.finsetCells ∩ native = Q := by
        ext u
        constructor
        · rintro hu
          obtain ⟨hc, hn⟩ := Finset.mem_inter.mp hu
          obtain ⟨k, _, hk⟩ := Finset.mem_biUnion.mp hn
          by_cases he : i = k
          · subst k
            exact hOwn ▸ Finset.mem_inter.mpr ⟨hk, hc⟩
          · exact (Finset.disjoint_left.mp (S.local_foreign_column_disjoint k i (Ne.symm he)) hk hc).elim
        · intro hu
          have hi := native_q_subset_column a q start height level length (leftEdge B margin)
            (rightEdge B margin) spineY i hu
          have hn : u ∈ localArena a T q y start height i := by
            have hh : u ∈ localArena a T q y start height i ∩ C.finsetCells := hOwn.symm ▸ hu
            exact (Finset.mem_inter.mp hh).1
          exact Finset.mem_inter.mpr ⟨hi, Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hn⟩⟩
      have hRemove : C.finsetCells \ native = C.finsetCells \ Q := by
        ext u
        have he : (u ∈ C.finsetCells ∧ u ∈ native) ↔ u ∈ Q := by
          simpa only [Finset.mem_inter] using Finset.ext_iff.mp hInter u
        simp only [Finset.mem_sdiff]
        constructor
        · rintro ⟨hc, hn⟩
          exact ⟨hc, fun hq => hn (he.mpr hq).2⟩
        · rintro ⟨hc, hq⟩
          exact ⟨hc, fun hn => hq (he.mp ⟨hc, hn⟩)⟩
      refine hRemove.trans ?_
      exact column_sdiff_native a (q i) (start i) level (height i) length (by
        rcases S.commonNative i with hc | hc
        · exact Or.inl (by omega)
        · exact Or.inr (by omega))
    | inr v =>
      cases v with
      | inl i => exact Finset.sdiff_eq_self_of_disjoint (hSide (PrivateColumnComb.stem a (q i) spineY))
      | inr v =>
        exact Finset.sdiff_eq_self_of_disjoint
          (hSide (PrivateColumnComb.spine a (leftEdge B margin) (rightEdge B margin) spineY))
  change arena a T q y start height level length (leftEdge B margin) (rightEdge B margin) spineY \ native = _
  rw [arena_eq a T q y start height level length (leftEdge B margin) (rightEdge B margin) spineY hT S.sourceX]
  change (coreArena a q start height level length (leftEdge B margin) (rightEdge B margin) spineY ∪ native) \ native = _
  rw [Finset.union_sdiff_distrib, Finset.sdiff_self, Finset.union_empty]
  have hDistrib : coreArena a q start height level length (leftEdge B margin) (rightEdge B margin) spineY \ native =
      Finset.univ.biUnion (fun v =>
        (coreCell a q start height level length (leftEdge B margin) (rightEdge B margin) spineY v).finsetCells \ native) := by
    ext u
    constructor
    · rintro hu
      obtain ⟨hc, hn⟩ := Finset.mem_sdiff.mp hu
      obtain ⟨v, _, hv⟩ := Finset.mem_biUnion.mp hc
      exact Finset.mem_biUnion.mpr ⟨v, Finset.mem_univ _, Finset.mem_sdiff.mpr ⟨hv, hn⟩⟩
    · rintro hu
      obtain ⟨v, _, hv⟩ := Finset.mem_biUnion.mp hu
      obtain ⟨hc, hn⟩ := Finset.mem_sdiff.mp hv
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨v, Finset.mem_univ _, hc⟩, hn⟩
  rw [hDistrib]
  exact Finset.biUnion_congr rfl (fun v _ => hCell v)

end ContinuousRectangleTilings.PrivateWrapper
