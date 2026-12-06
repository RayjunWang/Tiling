import Theorems.RectangleTilingsPrivateWrapperBackbone

/-! The private collector has an unused point on the literal lower
lateral face, uniformly at every normal height. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section

namespace ContinuousRectangleTilings.PrivateWrapper

open TerminalEscapes SparseDetours

theorem exists_boundary_backbone {κ : Type} [Fintype κ]
    (a N bound : ℕ) (B : HalfOpenLatticeBox 2) (T : κ → HalfOpenLatticeBox 2)
    (q : κ → Site 2) (y start : κ → ℤ) (height : κ → ℕ)
    (level : ℤ) (length : ℕ) (left right s : ℤ)
    (hN : Fintype.card κ ≤ N) (ha : a ≤ bound)
    (hHull : ∀ i, (hull a (T i) (q i) (y i)).upper 1 -
      (hull a (T i) (q i) (y i)).lower 1 ≤ (bound : ℤ))
    (hOrdered : ∀ i j, (T i).lower j ≤ (T i).upper j)
    (hSourceX : ∀ i, (T i).upper 0 ≤ q i 0 ∨ q i 0 + (a : ℤ) ≤ (T i).lower 0)
    (hBase : B.lower 0 < B.upper 0)
    (hColumns : ∀ i, B.lower 0 < q i 0) (hLeft : B.lower 0 < left)
    (hRoom : 2 * reach (N + 1) 1 bound 1 0 + 1 ≤ B.upper 1 - B.lower 1) :
    ∃ p ∈ B.cells, p 0 = B.lower 0 ∧
      ∀ z : ℤ, liftSite z p ∉ arena a T q y start height level length left right s := by
  classical
  have hReach : 0 ≤ reach (N + 1) 1 bound 1 0 := reach_nonneg _ _ _ _ _ (by decide)
  have hB : B.lower 1 ≤ B.upper 1 - 1 := by omega
  let F : Finset (κ ⊕ Unit) := Finset.univ.disjSum {()}
  let O : κ ⊕ Unit → HalfOpenLatticeBox 2 := Sum.elim
    (fun i => hull a (T i) (q i) (y i)) (fun _ => PrivateColumnComb.spine a left right s)
  have hCount : F.card ≤ N + 1 := by
    simpa only [F, Finset.card_disjSum, Finset.card_univ, Finset.card_singleton] using Nat.add_le_add_right hN 1
  have hWidth (i : κ ⊕ Unit) (_ : i ∈ F) : (O i).upper 1 - (O i).lower 1 ≤ (bound : ℤ) := by
    cases i with
    | inl i => exact hHull i
    | inr i =>
      change s + (a : ℤ) - s ≤ (bound : ℤ)
      have hh : (a : ℤ) ≤ bound := Int.ofNat_le.mpr ha
      omega
  obtain ⟨v, hvLo, hvHi, _, _, hv⟩ := exists_corridor_near F O (N + 1) 1 bound 1 0
    (by decide) 1 hCount hWidth (B.lower 1) (B.upper 1 - 1) (B.lower 1)
    ⟨le_rfl, hB⟩ (by omega)
  let p : Site 2 := ![B.lower 0, v]
  have hp : p ∈ B.cells := by
    intro j
    fin_cases j
    · exact ⟨le_rfl, hBase⟩
    · exact ⟨hvLo, by change v < B.upper 1; omega⟩
  have hvHull (i : κ) : v < (hull a (T i) (q i) (y i)).lower 1 ∨
      (hull a (T i) (q i) (y i)).upper 1 ≤ v := by
    have hc := hv (.inl i) (Finset.inl_mem_disjSum.mpr (Finset.mem_univ _))
    change v + (1 : ℤ) + 0 ≤ (hull a (T i) (q i) (y i)).lower 1 ∨
      (hull a (T i) (q i) (y i)).upper 1 + 0 ≤ v at hc
    omega
  refine ⟨p, hp, rfl, ?_⟩
  intro z hz
  rw [arena_eq a T q y start height level length left right s hOrdered hSourceX] at hz
  rcases Finset.mem_union.mp hz with hCore | hLocal
  · obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hCore
    cases i with
    | inl i =>
      have hq := (tailPrismBox_slice _ _ _ _ _).mp hi
      have hh := (((square a (q i)).mem_finsetCells_iff _).mp hq.2.2) 0
      change q i 0 ≤ B.lower 0 ∧ B.lower 0 < q i 0 + (a : ℤ) at hh
      have hc := hColumns i
      omega
    | inr i =>
      cases i with
      | inl i =>
        have hq := (tailPrismBox_slice _ _ _ _ _).mp hi
        have hh := PrivateColumnComb.stem_xbounds a (q i) s p hq.2.2
        change q i 0 ≤ B.lower 0 ∧ B.lower 0 < q i 0 + (a : ℤ) at hh
        have hc := hColumns i
        omega
      | inr i =>
        have hq := (tailPrismBox_slice _ _ _ _ _).mp hi
        have hh := (((PrivateColumnComb.spine a left right s).mem_finsetCells_iff _).mp hq.2.2) 0
        change left ≤ B.lower 0 ∧ B.lower 0 < right at hh
        omega
  · obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hLocal
    have hq := (localArena_slice a T q y start height i z p).mp hi
    have hh := (((hull a (T i) (q i) (y i)).mem_finsetCells_iff _).mp
      (hull_contains a (T i) (q i) (y i) hq.2.2)) 1
    change (hull a (T i) (q i) (y i)).lower 1 ≤ v ∧ v < (hull a (T i) (q i) (y i)).upper 1 at hh
    rcases hvHull i with h | h <;> omega

end ContinuousRectangleTilings.PrivateWrapper
