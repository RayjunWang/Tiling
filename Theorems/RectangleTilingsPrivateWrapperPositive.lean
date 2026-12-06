import Theorems.RectangleTilingsPrivateWrapperChart

/-! A positive original-tile filling of the entire collective wrapper. -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section

namespace ContinuousRectangleTilings.PrivateWrapper

open TerminalEscapes TerminalEscapePartition SparseDetours

theorem positive_aligned_cells {V : Type} [Fintype V] {P : Finset (Box 3)} (R : ↥P)
    (a : ℕ) (C : V → HalfOpenLatticeBox 3) (base : Site 3)
    (hR : ∀ j, (R.val j : ℤ) ∣ a)
    (hPhase : ∀ v j, Int.ModEq (a : ℤ) ((C v).lower j) (base j) ∧ Int.ModEq (a : ℤ) ((C v).upper j) (base j))
    (hDisj : Pairwise fun v w => Disjoint (C v).finsetCells (C w).finsetCells)
    (hOrd : ∀ v j, (C v).lower j ≤ (C v).upper j) :
    FiniteRegionTiling P (Finset.univ.biUnion (fun v => (C v).finsetCells)) := by
  classical
  apply FiniteRegionTiling.biUnion
  · intro v _ w _ hvw
    exact hDisj hvw
  · intro v _
    have hDiv (j : Fin 3) : (R.val j : ℤ) ∣ (C v).upper j - (C v).lower j :=
      (hR j).trans (Int.modEq_iff_dvd.mp ((hPhase v j).1.trans (hPhase v j).2.symm))
    obtain ⟨tiles, _, hTiles, hCover⟩ := exists_multipleGridTiling (C v) R (hOrd v) hDiv
    exact ⟨tiles, hTiles, hCover⟩

/-- Positive tileability of the actual collective wrapper, independent
of the charges of its individual physical terminal holes. -/
theorem exists_positive_tiling {κ : Type} [Fintype κ] {P : Finset (Box 3)} (R : ↥P)
    (a : ℕ) (T : κ → HalfOpenLatticeBox 2) (q : κ → Site 2) (y start : κ → ℤ) (height : κ → ℕ)
    (level : ℤ) (length : ℕ) (left right s : ℤ) (base : Site 2)
    (hR : ∀ j, (R.val j : ℤ) ∣ a)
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
    (hY : ∀ i, q i 1 + (a : ℤ) + a ≤ s ∨ s + (a : ℤ) + a ≤ q i 1)
    (hLeft : Int.ModEq (a : ℤ) left (base 0)) (hRight : Int.ModEq (a : ℤ) right (base 0))
    (hS : Int.ModEq (a : ℤ) s (base 1)) :
    FiniteRegionTiling P (arena a T q y start height level length left right s) := by
  have hOrd (i : κ) (j : Fin 2) : (T i).lower j ≤ (T i).upper j := by have h := hTFat i j; omega
  have hY' (i : κ) : q i 1 + (a : ℤ) ≤ s ∨ s + (a : ℤ) ≤ q i 1 := by rcases hY i with h | h; exact Or.inl (by omega); exact Or.inr (by omega)
  have hDisj := PrivateWrapper.cells_disjoint a T q y start height level length left right s
    hOrd hSourceX hLocal hForeign hCommon hX hY'
  have hFat := cells_fat a T q y start height level length left right s hHFat hTDiv hQ hy hH hWidth hY
  have hPhase := cells_phase a T q y start height level length left right s base hStart hHeight hLength hBase hTDiv hQ hy hLeft hRight hS
  exact positive_aligned_cells R a (cell a T q y start height level length left right s) (Fin.cons level base)
    hR hPhase hDisj (fun i j => by have hh := hFat i j; omega)

end ContinuousRectangleTilings.PrivateWrapper
