import Theorems.RectangleTilingsPrivateColumnComb
import Theorems.RectangleTilingsTerminalEscapePositive

/-!
# The disjoint collective physical wrapper

Local escapes retain their terminal cells and omit their private Q cell.
The omitted cell is contained in the actual long normal column. One whole
common spine and its straight branches join all those columns.
-/

set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section

namespace ContinuousRectangleTilings.PrivateWrapper

open TerminalEscapes TerminalEscapePartition SparseDetours

def qIndex : TerminalEscapePartition.Index := .inr (.inl 0)

def columnStart {κ : Type} (start : κ → ℤ) (level : ℤ) (i : κ) : ℤ := min (start i) level

def columnFinish {κ : Type} (start : κ → ℤ) (height : κ → ℕ) (level : ℤ) (length : ℕ) (i : κ) : ℤ :=
  max (start i + height i) (level + length)

def columnHeight {κ : Type} (start : κ → ℤ) (height : κ → ℕ) (level : ℤ) (length : ℕ) (i : κ) : ℕ :=
  (columnFinish start height level length i - columnStart start level i).toNat

theorem columnHeight_cast {κ : Type} (start : κ → ℤ) (height : κ → ℕ) (level : ℤ) (length : ℕ) (i : κ) :
    (columnHeight start height level length i : ℤ) =
      columnFinish start height level length i - columnStart start level i := by
  apply Int.toNat_of_nonneg
  have hLow := min_le_left (start i) level
  have hHigh := le_max_left (start i + height i) (level + length)
  dsimp [columnFinish, columnStart]
  omega

theorem column_contains_native {κ : Type} (start : κ → ℤ) (height : κ → ℕ) (level : ℤ) (length : ℕ) (i : κ) :
    columnStart start level i ≤ start i ∧ start i + (height i : ℤ) ≤
      columnStart start level i + columnHeight start height level length i := by
  rw [columnHeight_cast]
  exact ⟨min_le_left _ _, by have hh := le_max_left (start i + height i) (level + length); dsimp [columnFinish]; omega⟩

theorem column_contains_common {κ : Type} (start : κ → ℤ) (height : κ → ℕ) (level : ℤ) (length : ℕ) (i : κ) :
    columnStart start level i ≤ level ∧ level + (length : ℤ) ≤
      columnStart start level i + columnHeight start height level length i := by
  rw [columnHeight_cast]
  exact ⟨min_le_right _ _, by have hh := le_max_right (start i + height i) (level + length); dsimp [columnFinish]; omega⟩

abbrev LocalSlot {κ : Type} (a : ℕ) (T : κ → HalfOpenLatticeBox 2) (q : κ → Site 2) (y : κ → ℤ) :=
  Σ i : κ, ↥((live a (T i) (q i) (y i)).erase qIndex)

abbrev Index {κ : Type} (a : ℕ) (T : κ → HalfOpenLatticeBox 2) (q : κ → Site 2) (y : κ → ℤ) :=
  LocalSlot a T q y ⊕ PrivateColumnComb.Index κ

def coreCell {κ : Type} (a : ℕ) (q : κ → Site 2) (start : κ → ℤ) (height : κ → ℕ)
    (level : ℤ) (length : ℕ) (left right s : ℤ) : PrivateColumnComb.Index κ → HalfOpenLatticeBox 3 :=
  PrivateColumnComb.cell a q (columnStart start level) (columnHeight start height level length) level length left right s

def cell {κ : Type} (a : ℕ) (T : κ → HalfOpenLatticeBox 2) (q : κ → Site 2) (y start : κ → ℤ) (height : κ → ℕ)
    (level : ℤ) (length : ℕ) (left right s : ℤ) : Index a T q y → HalfOpenLatticeBox 3 :=
  Sum.elim (fun p => tailPrismBox (start p.1) (height p.1) (primitive a (T p.1) (q p.1) (y p.1) p.2.val))
    (coreCell a q start height level length left right s)

def localArena {κ : Type} (a : ℕ) (T : κ → HalfOpenLatticeBox 2) (q : κ → Site 2) (y start : κ → ℤ)
    (height : κ → ℕ) (i : κ) : Finset (Site 3) := tailPrismCells (start i) (height i) (cells a (T i) (q i) (y i))

def coreArena {κ : Type} [Fintype κ] (a : ℕ) (q : κ → Site 2) (start : κ → ℤ) (height : κ → ℕ)
    (level : ℤ) (length : ℕ) (left right s : ℤ) : Finset (Site 3) :=
  Finset.univ.biUnion (fun i => (coreCell a q start height level length left right s i).finsetCells)

def arena {κ : Type} [Fintype κ] (a : ℕ) (T : κ → HalfOpenLatticeBox 2) (q : κ → Site 2)
    (y start : κ → ℤ) (height : κ → ℕ) (level : ℤ) (length : ℕ) (left right s : ℤ) : Finset (Site 3) :=
  Finset.univ.biUnion (fun i => (cell a T q y start height level length left right s i).finsetCells)

theorem index_card_le {κ : Type} [Fintype κ] (a : ℕ) (ha : 0 < a)
    (T : κ → HalfOpenLatticeBox 2) (q : κ → Site 2) (y : κ → ℤ) :
    Fintype.card (Index a T q y) ≤ 8 * Fintype.card κ + 1 := by
  classical
  have hErase (i : κ) : ((live a (T i) (q i) (y i)).erase qIndex).card ≤ 6 := by
    have hQ : qIndex ∈ live a (T i) (q i) (y i) := by
      apply (mem_live _ _ _ _ _).mpr
      intro j
      rw [show primitive a (T i) (q i) (y i) qIndex = square a (q i) from primitive_target _ _ _ _]
      change q i j < q i j + (a : ℤ)
      have hh := Int.natCast_pos.mpr ha
      omega
    have hc := live_card_le a (T i) (q i) (y i)
    rw [Finset.card_erase_of_mem hQ]
    omega
  have hLocal : Fintype.card (LocalSlot a T q y) ≤ 6 * Fintype.card κ := by
    simp only [LocalSlot, Fintype.card_sigma, Fintype.card_coe]
    have hc := Finset.sum_le_sum (fun i (_ : i ∈ (Finset.univ : Finset κ)) => hErase i)
    simpa [mul_comm] using hc
  simp only [Index, Fintype.card_sum, Fintype.card_unit]
  omega

theorem local_cell_subset {κ : Type} (a : ℕ) (T : κ → HalfOpenLatticeBox 2) (q : κ → Site 2)
    (y start : κ → ℤ) (height : κ → ℕ) (level : ℤ) (length : ℕ) (left right s : ℤ)
    (hOrdered : ∀ i j, (T i).lower j ≤ (T i).upper j)
    (hX : ∀ i, (T i).upper 0 ≤ q i 0 ∨ q i 0 + (a : ℤ) ≤ (T i).lower 0)
    (p : LocalSlot a T q y) :
    (cell a T q y start height level length left right s (.inl p)).finsetCells ⊆ localArena a T q y start height p.1 := by
  intro z hz
  change z ∈ (tailPrismBox (start p.1) (height p.1) (primitive a (T p.1) (q p.1) (y p.1) p.2.val)).finsetCells at hz
  rw [← tailPrismCells_box] at hz
  obtain ⟨hl, hu, hp⟩ := (mem_tailPrismCells _ _ _ z).mp hz
  apply (mem_tailPrismCells _ _ _ z).mpr
  refine ⟨hl, hu, ?_⟩
  rw [← primitive_cover a (T p.1) (q p.1) (y p.1) (hOrdered p.1) (hX p.1)]
  exact Finset.mem_biUnion.mpr ⟨p.2.val, Finset.mem_univ _, hp⟩

theorem native_q_subset_column {κ : Type} (a : ℕ) (q : κ → Site 2) (start : κ → ℤ) (height : κ → ℕ)
    (level : ℤ) (length : ℕ) (left right s : ℤ) (i : κ) :
    (tailPrismBox (start i) (height i) (square a (q i))).finsetCells ⊆
      (coreCell a q start height level length left right s (.inl i)).finsetCells := by
  intro z hz
  rw [← tailPrismCells_box] at hz
  obtain ⟨hl, hu, hp⟩ := (mem_tailPrismCells _ _ _ z).mp hz
  change z ∈ (tailPrismBox (columnStart start level i) (columnHeight start height level length i) (square a (q i))).finsetCells
  rw [← tailPrismCells_box]
  apply (mem_tailPrismCells _ _ _ z).mpr
  have hh := column_contains_native start height level length i
  exact ⟨hh.1.trans hl, hu.trans_le hh.2, hp⟩

theorem core_subset_arena {κ : Type} [Fintype κ] (a : ℕ) (T : κ → HalfOpenLatticeBox 2) (q : κ → Site 2)
    (y start : κ → ℤ) (height : κ → ℕ) (level : ℤ) (length : ℕ) (left right s : ℤ) :
    coreArena a q start height level length left right s ⊆ arena a T q y start height level length left right s := by
  intro z hz
  obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hz
  exact Finset.mem_biUnion.mpr ⟨.inr i, Finset.mem_univ _, hi⟩

theorem local_subset_arena {κ : Type} [Fintype κ] (a : ℕ) (T : κ → HalfOpenLatticeBox 2) (q : κ → Site 2)
    (y start : κ → ℤ) (height : κ → ℕ) (level : ℤ) (length : ℕ) (left right s : ℤ)
    (hOrdered : ∀ i j, (T i).lower j ≤ (T i).upper j)
    (hX : ∀ i, (T i).upper 0 ≤ q i 0 ∨ q i 0 + (a : ℤ) ≤ (T i).lower 0) (i : κ) :
    localArena a T q y start height i ⊆ arena a T q y start height level length left right s := by
  classical
  intro z hz
  obtain ⟨hl, hu, hp⟩ := (mem_tailPrismCells _ _ _ z).mp hz
  rw [← live_cover a (T i) (q i) (y i) (hOrdered i) (hX i)] at hp
  obtain ⟨p, hpL, hp⟩ := Finset.mem_biUnion.mp hp
  have hzp : z ∈ (tailPrismBox (start i) (height i) (primitive a (T i) (q i) (y i) p)).finsetCells := by
    rw [← tailPrismCells_box]
    exact (mem_tailPrismCells _ _ _ z).mpr ⟨hl, hu, hp⟩
  by_cases he : p = qIndex
  · subst p
    rw [show primitive a (T i) (q i) (y i) qIndex = square a (q i) from primitive_target _ _ _ _] at hzp
    exact core_subset_arena a T q y start height level length left right s
      (Finset.mem_biUnion.mpr ⟨.inl i, Finset.mem_univ _, native_q_subset_column a q start height level length left right s i hzp⟩)
  · exact Finset.mem_biUnion.mpr ⟨.inl ⟨i, ⟨p, Finset.mem_erase.mpr ⟨he, hpL⟩⟩⟩, Finset.mem_univ _, hzp⟩

theorem arena_eq {κ : Type} [Fintype κ] (a : ℕ) (T : κ → HalfOpenLatticeBox 2) (q : κ → Site 2)
    (y start : κ → ℤ) (height : κ → ℕ) (level : ℤ) (length : ℕ) (left right s : ℤ)
    (hOrdered : ∀ i j, (T i).lower j ≤ (T i).upper j)
    (hX : ∀ i, (T i).upper 0 ≤ q i 0 ∨ q i 0 + (a : ℤ) ≤ (T i).lower 0) :
    arena a T q y start height level length left right s = coreArena a q start height level length left right s ∪
      Finset.univ.biUnion (localArena a T q y start height) := by
  ext z
  constructor
  · intro h
    obtain ⟨p, _, hp⟩ := Finset.mem_biUnion.mp h
    cases p with
    | inl p => exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨p.1, Finset.mem_univ _,
        local_cell_subset a T q y start height level length left right s hOrdered hX p hp⟩)
    | inr p => exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨p, Finset.mem_univ _, hp⟩)
  · intro h
    rcases Finset.mem_union.mp h with h | h
    · exact core_subset_arena a T q y start height level length left right s h
    · obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp h
      exact local_subset_arena a T q y start height level length left right s hOrdered hX i hi

theorem normal_disjoint (A B : HalfOpenLatticeBox 2) (s t : ℤ) (hA hB : ℕ)
    (h : s + (hA : ℤ) ≤ t ∨ t + (hB : ℤ) ≤ s) :
    Disjoint (tailPrismBox s hA A).finsetCells (tailPrismBox t hB B).finsetCells := by
  apply Finset.disjoint_left.mpr
  intro z hzA hzB
  rw [← tailPrismCells_box] at hzA hzB
  have ha := (mem_tailPrismCells _ _ _ z).mp hzA
  have hb := (mem_tailPrismCells _ _ _ z).mp hzB
  rcases h with h | h <;> omega

theorem local_core_disjoint {κ : Type} (a : ℕ) (T : κ → HalfOpenLatticeBox 2) (q : κ → Site 2)
    (y start : κ → ℤ) (height : κ → ℕ) (level : ℤ) (length : ℕ) (left right s : ℤ)
    (hOrdered : ∀ i j, (T i).lower j ≤ (T i).upper j)
    (hX : ∀ i, (T i).upper 0 ≤ q i 0 ∨ q i 0 + (a : ℤ) ≤ (T i).lower 0)
    (hForeign : ∀ i j, i ≠ j → Disjoint (localArena a T q y start height i)
      (coreCell a q start height level length left right s (.inl j)).finsetCells)
    (hCommon : ∀ i, start i + (height i : ℤ) ≤ level ∨ level + (length : ℤ) ≤ start i)
    (p : LocalSlot a T q y) (j : PrivateColumnComb.Index κ) :
    Disjoint (cell a T q y start height level length left right s (.inl p)).finsetCells
      (coreCell a q start height level length left right s j).finsetCells := by
  classical
  cases j with
  | inl j =>
    by_cases he : p.1 = j
    · subst j
      have hP := (Finset.mem_erase.mp p.2.property).1
      have hD := primitive_disjoint a (T p.1) (q p.1) (y p.1) (hOrdered p.1 1) (hX p.1) hP
      dsimp only at hD
      rw [show primitive a (T p.1) (q p.1) (y p.1) qIndex = square a (q p.1) from primitive_target _ _ _ _] at hD
      exact PrivateColumnComb.tail_disjoint _ _ hD _ _ _ _
    · apply Finset.disjoint_left.mpr
      intro z hzL hzC
      exact Finset.disjoint_left.mp (hForeign p.1 j he)
        (local_cell_subset a T q y start height level length left right s hOrdered hX p hzL) hzC
  | inr j =>
    cases j with
    | inl j => exact normal_disjoint _ _ _ _ _ _ (hCommon p.1)
    | inr j => exact normal_disjoint _ _ _ _ _ _ (hCommon p.1)

theorem cells_disjoint {κ : Type} (a : ℕ) (T : κ → HalfOpenLatticeBox 2) (q : κ → Site 2)
    (y start : κ → ℤ) (height : κ → ℕ) (level : ℤ) (length : ℕ) (left right s : ℤ)
    (hOrdered : ∀ i j, (T i).lower j ≤ (T i).upper j)
    (hSourceX : ∀ i, (T i).upper 0 ≤ q i 0 ∨ q i 0 + (a : ℤ) ≤ (T i).lower 0)
    (hLocal : Pairwise fun i j => Disjoint (localArena a T q y start height i) (localArena a T q y start height j))
    (hForeign : ∀ i j, i ≠ j → Disjoint (localArena a T q y start height i)
      (coreCell a q start height level length left right s (.inl j)).finsetCells)
    (hCommon : ∀ i, start i + (height i : ℤ) ≤ level ∨ level + (length : ℤ) ≤ start i)
    (hX : Pairwise fun i j => q i 0 + (a : ℤ) ≤ q j 0 ∨ q j 0 + (a : ℤ) ≤ q i 0)
    (hY : ∀ i, q i 1 + (a : ℤ) ≤ s ∨ s + (a : ℤ) ≤ q i 1) :
    Pairwise fun i j => Disjoint (cell a T q y start height level length left right s i).finsetCells
      (cell a T q y start height level length left right s j).finsetCells := by
  classical
  intro i j hij
  cases i with
  | inl p =>
    cases j with
    | inr j => exact local_core_disjoint a T q y start height level length left right s hOrdered hSourceX hForeign hCommon p j
    | inl r =>
      rcases p with ⟨i, p⟩
      rcases r with ⟨j, r⟩
      by_cases he : i = j
      · subst j
        have hPR : p.val ≠ r.val := by
          intro h
          have hr : p = r := Subtype.ext h
          subst r
          exact hij rfl
        exact PrivateColumnComb.tail_disjoint _ _
          (primitive_disjoint a (T i) (q i) (y i) (hOrdered i 1) (hSourceX i) hPR) _ _ _ _
      · apply Finset.disjoint_left.mpr
        intro z hzP hzR
        exact Finset.disjoint_left.mp (hLocal he)
          (local_cell_subset a T q y start height level length left right s hOrdered hSourceX ⟨i, p⟩ hzP)
          (local_cell_subset a T q y start height level length left right s hOrdered hSourceX ⟨j, r⟩ hzR)
  | inr i =>
    cases j with
    | inl p => exact (local_core_disjoint a T q y start height level length left right s hOrdered hSourceX hForeign hCommon p i).symm
    | inr j =>
      exact PrivateColumnComb.cells_disjoint a q (columnStart start level)
        (columnHeight start height level length) level length left right s hX hY
        (fun h => hij (congrArg Sum.inr h))

end ContinuousRectangleTilings.PrivateWrapper
