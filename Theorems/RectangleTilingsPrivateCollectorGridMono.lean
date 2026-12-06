import Theorems.RectangleTilingsPrivateCollectorGridEdges

/-! Moving only the two spine ends inward retains every source, column
and stem and inherits every old carrier avoidance from literal inclusion. -/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings.PrivateWrapper

theorem arena_edges_mono {κ : Type} [Fintype κ]
    (a : ℕ) (T : κ → HalfOpenLatticeBox 2) (q : κ → Site 2)
    (y start : κ → ℤ) (height : κ → ℕ) (level : ℤ) (length : ℕ)
    (spineY left right innerLeft innerRight : ℤ)
    (hLeft : left ≤ innerLeft) (hRight : innerRight ≤ right) :
    arena a T q y start height level length innerLeft innerRight spineY ⊆
      arena a T q y start height level length left right spineY := by
  classical
  intro u hu
  obtain ⟨v, _, hv⟩ := Finset.mem_biUnion.mp hu
  refine Finset.mem_biUnion.mpr ⟨v, Finset.mem_univ _, ?_⟩
  cases v with
  | inl p => exact hv
  | inr v =>
    cases v with
    | inl i => exact hv
    | inr v =>
      cases v with
      | inl i => exact hv
      | inr p =>
        rw [HalfOpenLatticeBox.mem_finsetCells_iff] at hv ⊢
        intro j
        have hh := hv j
        fin_cases j
        · exact hh
        · change innerLeft ≤ u 1 ∧ u 1 < innerRight at hh
          change left ≤ u 1 ∧ u 1 < right
          omega
        · exact hh

end ContinuousRectangleTilings.PrivateWrapper
