import Theorems.RectangleTilingsPrivateWrapperConnectivity

/-! Fatness, phases and actual fat-face paths of the collective wrapper. -/

set_option autoImplicit false
set_option maxHeartbeats 2200000
noncomputable section

namespace ContinuousRectangleTilings.PrivateWrapper

open TerminalEscapes TerminalEscapePartition SparseDetours AlignedPartitionConnectivity

private theorem min_phase (a : ℕ) (x y base : ℤ) (hx : Int.ModEq (a : ℤ) x base) (hy : Int.ModEq (a : ℤ) y base) :
    Int.ModEq (a : ℤ) (min x y) base := by
  rcases le_total x y with h | h
  · simpa only [min_eq_left h] using hx
  · simpa only [min_eq_right h] using hy

private theorem max_phase (a : ℕ) (x y base : ℤ) (hx : Int.ModEq (a : ℤ) x base) (hy : Int.ModEq (a : ℤ) y base) :
    Int.ModEq (a : ℤ) (max x y) base := by
  rcases le_total x y with h | h
  · simpa only [max_eq_right h] using hy
  · simpa only [max_eq_left h] using hx

theorem column_phase {κ : Type} (a : ℕ) (start : κ → ℤ) (height : κ → ℕ) (level : ℤ) (length : ℕ)
    (hStart : ∀ i, Int.ModEq (a : ℤ) (start i) level) (hHeight : ∀ i, (a : ℤ) ∣ height i)
    (hLength : (a : ℤ) ∣ length) (i : κ) :
    Int.ModEq (a : ℤ) (columnStart start level i) level ∧ (a : ℤ) ∣ columnHeight start height level length i := by
  have hs : Int.ModEq (a : ℤ) (columnStart start level i) level :=
    min_phase a _ _ _ (hStart i) (Int.ModEq.refl _)
  have he : Int.ModEq (a : ℤ) (columnFinish start height level length i) level := by
    apply max_phase
    · simpa only [add_zero] using (hStart i).add (Int.modEq_zero_iff_dvd.mpr (hHeight i))
    · simpa only [add_zero] using (Int.ModEq.refl level).add (Int.modEq_zero_iff_dvd.mpr hLength)
  refine ⟨hs, ?_⟩
  rw [columnHeight_cast]
  exact Int.modEq_iff_dvd.mp (hs.trans he.symm)

theorem cells_fat {κ : Type} (a : ℕ) (T : κ → HalfOpenLatticeBox 2) (q : κ → Site 2)
    (y start : κ → ℤ) (height : κ → ℕ) (level : ℤ) (length : ℕ) (left right s : ℤ)
    (hHeight : ∀ i, a ≤ height i) (hTDiv : ∀ i j, (a : ℤ) ∣ (T i).upper j - (T i).lower j)
    (hQ : ∀ i j, Int.ModEq (a : ℤ) (q i j) ((T i).lower j))
    (hy : ∀ i, Int.ModEq (a : ℤ) (y i) ((T i).lower 1))
    (hH : a ≤ length) (hWidth : (a : ℤ) ≤ right - left)
    (hY : ∀ i, q i 1 + (a : ℤ) + a ≤ s ∨ s + (a : ℤ) + a ≤ q i 1) :
    ∀ i j, (a : ℤ) ≤ (cell a T q y start height level length left right s i).upper j -
      (cell a T q y start height level length left right s i).lower j := by
  intro i j
  cases i with
  | inl p =>
    refine Fin.cases ?_ (fun j => ?_) j
    · change (a : ℤ) ≤ start p.1 + (height p.1 : ℤ) - start p.1
      have hh := Int.ofNat_le.mpr (hHeight p.1)
      omega
    · exact live_fat a (T p.1) (q p.1) (y p.1) (hTDiv p.1) (hQ p.1) (hy p.1)
        p.2.val (Finset.mem_erase.mp p.2.property).2 j
  | inr i =>
    exact PrivateColumnComb.cells_fat a q (columnStart start level) (columnHeight start height level length)
      level length left right s hH (column_contains_common start height level length) hWidth hY i j

theorem cells_phase {κ : Type} (a : ℕ) (T : κ → HalfOpenLatticeBox 2) (q : κ → Site 2)
    (y start : κ → ℤ) (height : κ → ℕ) (level : ℤ) (length : ℕ) (left right s : ℤ) (base : Site 2)
    (hStart : ∀ i, Int.ModEq (a : ℤ) (start i) level) (hHeight : ∀ i, (a : ℤ) ∣ height i)
    (hLength : (a : ℤ) ∣ length) (hBase : ∀ i j, Int.ModEq (a : ℤ) ((T i).lower j) (base j))
    (hTDiv : ∀ i j, (a : ℤ) ∣ (T i).upper j - (T i).lower j)
    (hQ : ∀ i j, Int.ModEq (a : ℤ) (q i j) ((T i).lower j))
    (hy : ∀ i, Int.ModEq (a : ℤ) (y i) ((T i).lower 1))
    (hLeft : Int.ModEq (a : ℤ) left (base 0)) (hRight : Int.ModEq (a : ℤ) right (base 0))
    (hS : Int.ModEq (a : ℤ) s (base 1)) :
    ∀ i j, Int.ModEq (a : ℤ) ((cell a T q y start height level length left right s i).lower j)
        (Fin.cons (α := fun _ : Fin 3 => ℤ) level base j) ∧
      Int.ModEq (a : ℤ) ((cell a T q y start height level length left right s i).upper j)
        (Fin.cons (α := fun _ : Fin 3 => ℤ) level base j) := by
  have hQBase (i : κ) (j : Fin 2) := (hQ i j).trans (hBase i j)
  have hTBase (i : κ) (j : Fin 2) : Int.ModEq (a : ℤ) ((T i).lower j) (base j) ∧
      Int.ModEq (a : ℤ) ((T i).upper j) (base j) :=
    ⟨hBase i j, (Int.modEq_iff_dvd.mpr (hTDiv i j)).symm.trans (hBase i j)⟩
  intro i j
  cases i with
  | inl p =>
    refine Fin.cases ?_ (fun j => ?_) j
    · refine ⟨hStart p.1, ?_⟩
      simpa only [cell, Sum.elim_inl, tailPrismBox, Fin.cons_zero, add_zero] using
        (hStart p.1).add (Int.modEq_zero_iff_dvd.mpr (hHeight p.1))
    · exact primitive_phase a a (T p.1) (q p.1) base (y p.1) (dvd_refl _) (hTBase p.1) (hQBase p.1)
        ((hy p.1).trans (hBase p.1 1)) p.2.val j
  | inr i =>
    exact PrivateColumnComb.cells_phase a q (columnStart start level) (columnHeight start height level length)
      level length left right s base (fun i => (column_phase a start height level length hStart hHeight hLength i).1)
      (fun i => (column_phase a start height level length hStart hHeight hLength i).2)
      hLength hQBase hLeft hRight hS i j

def rootIndex {κ : Type} (a : ℕ) (T : κ → HalfOpenLatticeBox 2) (q : κ → Site 2) (y : κ → ℤ) : Index a T q y :=
  .inr (.inr (.inr ()))

/-- Genuine fat-face connectivity of the actually disjoint collective
wrapper, with physical source rooms retained as original primitives. -/
theorem fat_connected {κ : Type} [Fintype κ] (a : ℕ) (ha : 0 < a)
    (T : κ → HalfOpenLatticeBox 2) (q : κ → Site 2) (y start : κ → ℤ) (height : κ → ℕ)
    (level : ℤ) (length : ℕ) (left right s : ℤ) (base : Site 2)
    (hTFat : ∀ i j, (a : ℤ) ≤ (T i).upper j - (T i).lower j) (hHFat : ∀ i, a ≤ height i)
    (hTDiv : ∀ i j, (a : ℤ) ∣ (T i).upper j - (T i).lower j)
    (hQ : ∀ i j, Int.ModEq (a : ℤ) (q i j) ((T i).lower j)) (hy : ∀ i, Int.ModEq (a : ℤ) (y i) ((T i).lower 1))
    (hStart : ∀ i, Int.ModEq (a : ℤ) (start i) level) (hHeight : ∀ i, (a : ℤ) ∣ height i)
    (hLength : (a : ℤ) ∣ length) (hBase : ∀ i j, Int.ModEq (a : ℤ) ((T i).lower j) (base j))
    (hSourceX : ∀ i, (T i).upper 0 ≤ q i 0 ∨ q i 0 + (a : ℤ) ≤ (T i).lower 0)
    (hLocal : Pairwise fun i j => Disjoint (localArena a T q y start height i) (localArena a T q y start height j))
    (hForeign : ∀ i j, i ≠ j → Disjoint (localArena a T q y start height i)
      (coreCell a q start height level length left right s (.inl j)).finsetCells)
    (hCommon : ∀ i, start i + (height i : ℤ) ≤ level ∨ level + (length : ℤ) ≤ start i)
    (hX : Pairwise fun i j => q i 0 + (a : ℤ) ≤ q j 0 ∨ q j 0 + (a : ℤ) ≤ q i 0)
    (hH : a ≤ length) (hWidth : (a : ℤ) ≤ right - left)
    (hSpan : ∀ i, left ≤ q i 0 ∧ q i 0 + (a : ℤ) ≤ right)
    (hY : ∀ i, q i 1 + (a : ℤ) + a ≤ s ∨ s + (a : ℤ) + a ≤ q i 1)
    (hLeft : Int.ModEq (a : ℤ) left (base 0)) (hRight : Int.ModEq (a : ℤ) right (base 0))
    (hS : Int.ModEq (a : ℤ) s (base 1)) :
    ∀ i, Relation.ReflTransGen (fun u v => FatRectangularFaceAdjacent a
      (cell a T q y start height level length left right s u) (cell a T q y start height level length left right s v))
      (rootIndex a T q y) i := by
  classical
  have hOrd (i : κ) (j : Fin 2) : (T i).lower j ≤ (T i).upper j := by have h := hTFat i j; omega
  have hY' (i : κ) : q i 1 + (a : ℤ) ≤ s ∨ s + (a : ℤ) ≤ q i 1 := by rcases hY i with h | h; exact Or.inl (by omega); exact Or.inr (by omega)
  have hDisj := PrivateWrapper.cells_disjoint a T q y start height level length left right s
    hOrd hSourceX hLocal hForeign hCommon hX hY'
  have hFat := cells_fat a T q y start height level length left right s hHFat hTDiv hQ hy hH hWidth hY
  have hPhase := cells_phase a T q y start height level length left right s base hStart hHeight hLength hBase hTDiv hQ hy hLeft hRight hS
  have hMem (i : Index a T q y) : (cell a T q y start height level length left right s i).lower ∈
      (cell a T q y start height level length left right s i).finsetCells := by
    rw [HalfOpenLatticeBox.mem_finsetCells_iff]
    intro j
    have hh := hFat i j
    have ha' := Int.natCast_pos.mpr ha
    exact ⟨le_rfl, by omega⟩
  have hArenaMem (i : Index a T q y) : (cell a T q y start height level length left right s i).lower ∈
      arena a T q y start height level length left right s := Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hMem i⟩
  intro i
  have hp := PrivateWrapper.unit_connected a ha T q y start height level length left right s
    hTFat hHFat hSourceX hH hWidth hSpan hY _ _ (hArenaMem (rootIndex a T q y)) (hArenaMem i)
  exact box_path_of_site_path a (cell a T q y start height level length left right s)
    (Fin.cons level base) hPhase hDisj (hMem _) (hMem _) hp

theorem terminal_cell {κ : Type} (a : ℕ) (ha : 0 < a) (T : κ → HalfOpenLatticeBox 2) (q : κ → Site 2)
    (y start : κ → ℤ) (height : κ → ℕ) (level : ℤ) (length : ℕ) (left right s : ℤ)
    (hFat : ∀ i j, (a : ℤ) ≤ (T i).upper j - (T i).lower j) (i : κ) :
    ∃ v : Index a T q y, cell a T q y start height level length left right s v = tailPrismBox (start i) (height i) (T i) := by
  classical
  have hs : (.inl 0 : TerminalEscapePartition.Index) ∈ live a (T i) (q i) (y i) := by
    apply (mem_live _ _ _ _ _).mpr
    intro j
    rw [primitive_source]
    have hh := hFat i j
    have ha' := Int.natCast_pos.mpr ha
    omega
  refine ⟨.inl ⟨i, ⟨.inl 0, Finset.mem_erase.mpr ⟨by decide, hs⟩⟩⟩, ?_⟩
  change tailPrismBox (start i) (height i) (primitive a (T i) (q i) (y i) (.inl 0)) = _
  rw [primitive_source]

end ContinuousRectangleTilings.PrivateWrapper
