import Theorems.RectangleTilingsPrivateColumnExterior
import Theorems.RectangleTilingsPrivateWrapper

/-! Literal slices and projected clearance of the collective wrapper. -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section

namespace ContinuousRectangleTilings

open TerminalEscapes SparseDetours

theorem tailPrismBox_slice (start : ℤ) (height : ℕ) (T : HalfOpenLatticeBox 2)
    (z : ℤ) (p : Site 2) :
    liftSite z p ∈ (tailPrismBox start height T).finsetCells ↔
      start ≤ z ∧ z < start + (height : ℤ) ∧ p ∈ T.finsetCells := by
  rw [← tailPrismCells_box, mem_tailPrismCells]
  simp only [liftSite, Fin.cons_zero, Fin.cons_succ]

/-- Simultaneously active prisms cannot be separated in the normal
coordinate. Their actual physical separation is therefore transverse. -/
theorem tailPrismBox_projected_separation (A B : HalfOpenLatticeBox 2)
    (s t : ℤ) (hA hB : ℕ) (gap z : ℤ) (hGap : 0 ≤ gap)
    (hzA : s ≤ z ∧ z < s + (hA : ℤ)) (hzB : t ≤ z ∧ z < t + (hB : ℤ))
    (hSep : (tailPrismBox s hA A).SeparatedBy (tailPrismBox t hB B) gap) :
    A.SeparatedBy B gap := by
  obtain ⟨j, hj⟩ := hSep
  refine Fin.cases ?_ (fun k hk => ⟨k, hk⟩) j hj
  intro h
  change s + (hA : ℤ) + gap ≤ t ∨ t + (hB : ℤ) + gap ≤ s at h
  rcases h with h | h <;> omega

namespace PrivateWrapper

theorem localArena_slice {κ : Type} (a : ℕ) (T : κ → HalfOpenLatticeBox 2)
    (q : κ → Site 2) (y start : κ → ℤ) (height : κ → ℕ) (i : κ) (z : ℤ) (p : Site 2) :
    liftSite z p ∈ localArena a T q y start height i ↔
      start i ≤ z ∧ z < start i + (height i : ℤ) ∧ p ∈ cells a (T i) (q i) (y i) := by
  simp only [localArena, mem_tailPrismCells, liftSite, Fin.cons_zero, Fin.cons_succ]

theorem coreArena_slice_outside_common {κ : Type} [Fintype κ]
    (a : ℕ) (q : κ → Site 2) (start : κ → ℤ) (height : κ → ℕ)
    (level : ℤ) (length : ℕ) (left right s z : ℤ)
    (hz : z < level ∨ level + (length : ℤ) ≤ z) (p : Site 2) :
    liftSite z p ∈ coreArena a q start height level length left right s ↔
      ∃ i, columnStart start level i ≤ z ∧
        z < columnStart start level i + (columnHeight start height level length i : ℤ) ∧
          p ∈ (square a (q i)).finsetCells := by
  classical
  constructor
  · intro h
    obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp h
    cases i with
    | inl i => exact ⟨i, (tailPrismBox_slice _ _ _ _ _).mp hi⟩
    | inr i =>
      cases i with
      | inl i =>
        have hh := (tailPrismBox_slice level length (PrivateColumnComb.stem a (q i) s) z p).mp hi
        rcases hz with hz | hz <;> omega
      | inr i =>
        have hh := (tailPrismBox_slice level length (PrivateColumnComb.spine a left right s) z p).mp hi
        rcases hz with hz | hz <;> omega
  · rintro ⟨i, hi⟩
    exact Finset.mem_biUnion.mpr ⟨.inl i, Finset.mem_univ _, (tailPrismBox_slice _ _ _ _ _).mpr hi⟩

/-- Away from the common joining interval, the actual wrapper consists
exactly of active local escapes and active literal private columns. -/
theorem arena_slice_outside_common {κ : Type} [Fintype κ]
    (a : ℕ) (T : κ → HalfOpenLatticeBox 2) (q : κ → Site 2)
    (y start : κ → ℤ) (height : κ → ℕ) (level : ℤ) (length : ℕ) (left right s z : ℤ)
    (hOrdered : ∀ i j, (T i).lower j ≤ (T i).upper j)
    (hX : ∀ i, (T i).upper 0 ≤ q i 0 ∨ q i 0 + (a : ℤ) ≤ (T i).lower 0)
    (hz : z < level ∨ level + (length : ℤ) ≤ z) :
    {p | liftSite z p ∈ arena a T q y start height level length left right s} =
      {p | ∃ i, start i ≤ z ∧ z < start i + (height i : ℤ) ∧ p ∈ cells a (T i) (q i) (y i)} ∪
        {p | ∃ i, columnStart start level i ≤ z ∧
          z < columnStart start level i + (columnHeight start height level length i : ℤ) ∧
            p ∈ (square a (q i)).finsetCells} := by
  classical
  ext p
  rw [Set.mem_setOf_eq, arena_eq a T q y start height level length left right s hOrdered hX,
    Finset.mem_union, coreArena_slice_outside_common a q start height level length left right s z hz p]
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, localArena_slice, Set.mem_union,
    Set.mem_setOf_eq]
  exact or_comm

end PrivateWrapper
end ContinuousRectangleTilings
