import Theorems.RectangleTilingsPrivateCombPlanarExterior
import Theorems.RectangleTilingsPrivateWrapperSlices

/-! Literal common-spine slice readback and its planar exterior paths. -/

set_option autoImplicit false
set_option maxHeartbeats 2400000
noncomputable section

namespace ContinuousRectangleTilings

open TerminalEscapes SparseDetours

namespace PrivateColumnComb

theorem branch_mem_split (a : ℕ) (ha : 0 < a) (q : Site 2) (left right s : ℤ)
    (hSpan : left ≤ q 0 ∧ q 0 + (a : ℤ) ≤ right)
    (hY : q 1 + (a : ℤ) ≤ s ∨ s + (a : ℤ) ≤ q 1)
    (p : Site 2) (hp : p ∈ (CombPlacement.branch a (q 0) (q 1) s).finsetCells) :
    p ∈ (square a q).finsetCells ∨ p ∈ (stem a q s).finsetCells ∨ p ∈ (spine a left right s).finsetCells := by
  have hh := ((CombPlacement.branch a (q 0) (q 1) s).mem_finsetCells_iff _).mp hp
  have hx : q 0 ≤ p 0 ∧ p 0 < q 0 + (a : ℤ) := hh 0
  have hy : min (q 1) s ≤ p 1 ∧ p 1 < max (q 1) s + (a : ℤ) := hh 1
  have mk (R : HalfOpenLatticeBox 2) (h0 : R.lower 0 ≤ p 0 ∧ p 0 < R.upper 0)
      (h1 : R.lower 1 ≤ p 1 ∧ p 1 < R.upper 1) : p ∈ R.finsetCells := by
    rw [HalfOpenLatticeBox.mem_finsetCells_iff]
    intro j
    fin_cases j
    · exact h0
    · exact h1
  have ha' := Int.natCast_pos.mpr ha
  rcases hY with hY | hY
  · have hqs : q 1 ≤ s := by omega
    rw [min_eq_left hqs, max_eq_right hqs] at hy
    by_cases hQ : p 1 < q 1 + (a : ℤ)
    · exact Or.inl (mk _ hx ⟨hy.1, hQ⟩)
    · by_cases hS : p 1 < s
      · apply Or.inr ∘ Or.inl
        apply mk
        · simpa only [stem, if_pos hY] using hx
        · change (stem a q s).lower 1 ≤ p 1 ∧ p 1 < (stem a q s).upper 1
          simp only [stem, if_pos hY]
          exact ⟨by change q 1 + (a : ℤ) ≤ p 1; omega, hS⟩
      · exact Or.inr (Or.inr (mk _ ⟨hSpan.1.trans hx.1, hx.2.trans_le hSpan.2⟩
          ⟨by change s ≤ p 1; omega, hy.2⟩))
  · have hqs : s ≤ q 1 := by omega
    have hNot : ¬q 1 + (a : ℤ) ≤ s := by omega
    rw [min_eq_right hqs, max_eq_left hqs] at hy
    by_cases hS : p 1 < s + (a : ℤ)
    · exact Or.inr (Or.inr (mk _ ⟨hSpan.1.trans hx.1, hx.2.trans_le hSpan.2⟩ ⟨hy.1, hS⟩))
    · by_cases hQ : p 1 < q 1
      · apply Or.inr ∘ Or.inl
        apply mk
        · simpa only [stem, if_neg hNot] using hx
        · change (stem a q s).lower 1 ≤ p 1 ∧ p 1 < (stem a q s).upper 1
          simp only [stem, if_neg hNot]
          exact ⟨by change s + (a : ℤ) ≤ p 1; omega, hQ⟩
      · exact Or.inl (mk _ hx ⟨by change q 1 ≤ p 1; omega, hy.2⟩)

theorem square_subset_branch (a : ℕ) (q : Site 2) (s : ℤ) :
    (square a q).finsetCells ⊆ (CombPlacement.branch a (q 0) (q 1) s).finsetCells := by
  intro p hp
  have hh := ((square a q).mem_finsetCells_iff _).mp hp
  rw [HalfOpenLatticeBox.mem_finsetCells_iff]
  intro j
  fin_cases j
  · exact hh 0
  · have h := hh 1
    change q 1 ≤ p 1 ∧ p 1 < q 1 + (a : ℤ) at h
    change min (q 1) s ≤ p 1 ∧ p 1 < max (q 1) s + (a : ℤ)
    have hm := le_max_left (q 1) s
    exact ⟨(min_le_left _ _).trans h.1, by omega⟩

theorem stem_subset_branch (a : ℕ) (q : Site 2) (s : ℤ) :
    (stem a q s).finsetCells ⊆ (CombPlacement.branch a (q 0) (q 1) s).finsetCells := by
  intro p hp
  have hx := stem_xbounds a q s p hp
  have hy := (((stem a q s).mem_finsetCells_iff _).mp hp) 1
  rw [HalfOpenLatticeBox.mem_finsetCells_iff]
  intro j
  fin_cases j
  · exact hx
  · have hminQ := min_le_left (q 1) s
    have hminS := min_le_right (q 1) s
    have hmaxQ := le_max_left (q 1) s
    have hmaxS := le_max_right (q 1) s
    have ha' := Int.natCast_nonneg a
    change min (q 1) s ≤ p 1 ∧ p 1 < max (q 1) s + (a : ℤ)
    by_cases h : q 1 + (a : ℤ) ≤ s
    · change (stem a q s).lower 1 ≤ p 1 ∧ p 1 < (stem a q s).upper 1 at hy
      simp only [stem, if_pos h] at hy
      change q 1 + (a : ℤ) ≤ p 1 ∧ p 1 < s at hy
      omega
    · simp only [stem, if_neg h] at hy
      change s + (a : ℤ) ≤ p 1 ∧ p 1 < q 1 at hy
      omega

end PrivateColumnComb

namespace PrivateWrapper

theorem coreArena_slice_in_common {κ : Type} [Fintype κ]
    (a : ℕ) (ha : 0 < a) (q : κ → Site 2) (start : κ → ℤ) (height : κ → ℕ)
    (level : ℤ) (length : ℕ) (left right s z : ℤ)
    (hz : level ≤ z ∧ z < level + (length : ℤ))
    (hSpan : ∀ i, left ≤ q i 0 ∧ q i 0 + (a : ℤ) ≤ right)
    (hY : ∀ i, q i 1 + (a : ℤ) ≤ s ∨ s + (a : ℤ) ≤ q i 1) :
    {p | liftSite z p ∈ coreArena a q start height level length left right s} =
      (PrivateColumnComb.planarCells a q left right s : Set (Site 2)) := by
  classical
  ext p
  constructor
  · intro h
    obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp h
    cases i with
    | inl i =>
      have hp := (tailPrismBox_slice _ _ _ _ _).mp hi
      exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _,
        PrivateColumnComb.square_subset_branch a (q i) s hp.2.2⟩)
    | inr i =>
      cases i with
      | inl i =>
        have hp := (tailPrismBox_slice _ _ _ _ _).mp hi
        exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _,
          PrivateColumnComb.stem_subset_branch a (q i) s hp.2.2⟩)
      | inr i => exact Finset.mem_union_right _ ((tailPrismBox_slice _ _ _ _ _).mp hi).2.2
  · intro h
    rcases Finset.mem_union.mp h with h | h
    · obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp h
      rcases PrivateColumnComb.branch_mem_split a ha (q i) left right s (hSpan i) (hY i) p hi with h | h | h
      · have hn := column_contains_common start height level length i
        exact Finset.mem_biUnion.mpr ⟨.inl i, Finset.mem_univ _, (tailPrismBox_slice _ _ _ _ _).mpr
          ⟨hn.1.trans hz.1, hz.2.trans_le hn.2, h⟩⟩
      · exact Finset.mem_biUnion.mpr ⟨.inr (.inl i), Finset.mem_univ _, (tailPrismBox_slice _ _ _ _ _).mpr ⟨hz.1, hz.2, h⟩⟩
      · exact Finset.mem_biUnion.mpr ⟨.inr (.inr ()), Finset.mem_univ _, (tailPrismBox_slice _ _ _ _ _).mpr ⟨hz.1, hz.2, h⟩⟩
    · exact Finset.mem_biUnion.mpr ⟨.inr (.inr ()), Finset.mem_univ _, (tailPrismBox_slice _ _ _ _ _).mpr ⟨hz.1, hz.2, h⟩⟩

theorem arena_slice_in_common {κ : Type} [Fintype κ]
    (a : ℕ) (ha : 0 < a) (T : κ → HalfOpenLatticeBox 2) (q : κ → Site 2)
    (y start : κ → ℤ) (height : κ → ℕ) (level : ℤ) (length : ℕ) (left right s z : ℤ)
    (hz : level ≤ z ∧ z < level + (length : ℤ))
    (hOrdered : ∀ i j, (T i).lower j ≤ (T i).upper j)
    (hSourceX : ∀ i, (T i).upper 0 ≤ q i 0 ∨ q i 0 + (a : ℤ) ≤ (T i).lower 0)
    (hCommon : ∀ i, start i + (height i : ℤ) ≤ level ∨ level + (length : ℤ) ≤ start i)
    (hSpan : ∀ i, left ≤ q i 0 ∧ q i 0 + (a : ℤ) ≤ right)
    (hY : ∀ i, q i 1 + (a : ℤ) ≤ s ∨ s + (a : ℤ) ≤ q i 1) :
    {p | liftSite z p ∈ arena a T q y start height level length left right s} =
      (PrivateColumnComb.planarCells a q left right s : Set (Site 2)) := by
  classical
  rw [← coreArena_slice_in_common a ha q start height level length left right s z hz hSpan hY]
  ext p
  rw [Set.mem_setOf_eq, Set.mem_setOf_eq, arena_eq a T q y start height level length left right s hOrdered hSourceX,
    Finset.mem_union]
  constructor
  · rintro (h | h)
    · exact h
    · obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp h
      have hn := (localArena_slice a T q y start height i z p).mp hi
      rcases hCommon i with h | h <;> omega
  · exact Or.inl

/-- The actual wrapper has a connected planar exterior at every common
spine height, by the explicit free-ray proof for its exact comb slice. -/
theorem exterior_slice_connected_in_common {κ : Type} [Fintype κ]
    (a : ℕ) (ha : 0 < a) (B : HalfOpenLatticeBox 2)
    (T : κ → HalfOpenLatticeBox 2) (q : κ → Site 2)
    (y start : κ → ℤ) (height : κ → ℕ) (level : ℤ) (length : ℕ) (left right s z : ℤ)
    (hz : level ≤ z ∧ z < level + (length : ℤ))
    (hOrdered : ∀ i j, (T i).lower j ≤ (T i).upper j)
    (hSourceX : ∀ i, (T i).upper 0 ≤ q i 0 ∨ q i 0 + (a : ℤ) ≤ (T i).lower 0)
    (hCommon : ∀ i, start i + (height i : ℤ) ≤ level ∨ level + (length : ℤ) ≤ start i)
    (hSpan : ∀ i, left ≤ q i 0 ∧ q i 0 + (a : ℤ) ≤ right)
    (hY : ∀ i, q i 1 + (a : ℤ) ≤ s ∨ s + (a : ℤ) ≤ q i 1)
    (hLeft : B.lower 0 < left) (hWidth : left < right)
    (hQ : ∀ i, B.lower 1 < q i 1 ∧ q i 1 + (a : ℤ) < B.upper 1)
    (hS : B.lower 1 < s ∧ s + (a : ℤ) < B.upper 1) :
    RegionPathConnected LatticeUnitAdjacent
      (B.cells \ {p | liftSite z p ∈ arena a T q y start height level length left right s}) := by
  rw [arena_slice_in_common a ha T q y start height level length left right s z hz hOrdered hSourceX hCommon hSpan hY]
  intro p r hp hr
  have hp' : p ∈ B.finsetCells \ PrivateColumnComb.planarCells a q left right s :=
    Finset.mem_sdiff.mpr ⟨(B.mem_finsetCells_iff _).mpr hp.1, hp.2⟩
  have hr' : r ∈ B.finsetCells \ PrivateColumnComb.planarCells a q left right s :=
    Finset.mem_sdiff.mpr ⟨(B.mem_finsetCells_iff _).mpr hr.1, hr.2⟩
  have hPath := PrivateColumnComb.planar_exterior_connected a ha q left right s B
    hSpan hLeft hWidth hQ hS p hp' r hr'
  apply Relation.ReflTransGen.mono ?_ hPath
  intro u v h
  have hu := Finset.mem_sdiff.mp h.1
  have hv := Finset.mem_sdiff.mp h.2.1
  exact ⟨⟨(B.mem_finsetCells_iff _).mp hu.1, hu.2⟩,
    ⟨(B.mem_finsetCells_iff _).mp hv.1, hv.2⟩, h.2.2⟩

end PrivateWrapper
end ContinuousRectangleTilings
