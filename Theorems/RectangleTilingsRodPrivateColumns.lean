import Theorems.RectangleTilingsPrivateColumnPlacement

/-!
# Actual private columns avoiding arbitrarily long rods

The target normal coordinate is zero. A rod of normal direction one is
excluded only in coordinate two, and conversely. A zero-normal rod is
excluded in both bounded transverse coordinates. Terminal-room projections
are excluded in both coordinates as needed by the literal local escapes.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section

namespace ContinuousRectangleTilings.RodPrivateColumns

open SparseDetours PrivateColumnPlacement

def transverse (R : HalfOpenLatticeBox 3) : HalfOpenLatticeBox 2 :=
  ⟨fun j => R.lower j.succ, fun j => R.upper j.succ⟩

def forbidden {κ ι : Type} [DecidableEq ι] (I : Finset κ) (J : Finset ι)
    (normal : ι → Fin 3) (j : Fin 2) : Finset (κ ⊕ ι) :=
  I.disjSum (J.filter (fun r => normal r ≠ j.succ))

def obstacle {κ ι : Type} (T : κ → HalfOpenLatticeBox 2) (R : ι → HalfOpenLatticeBox 3) :
    κ ⊕ ι → HalfOpenLatticeBox 2 := Sum.elim T (fun r => transverse (R r))

theorem column_avoids_rod (a gap : ℕ) (q : Site 2) (R : HalfOpenLatticeBox 3) (normal : Fin 3)
    (hClear : ∀ j : Fin 2, normal ≠ j.succ → corridorClear a gap (transverse R) j (q j))
    (start : ℤ) (height : ℕ) :
    (tailPrismBox start height (square a q)).SeparatedBy R gap := by
  by_cases hn : normal = (1 : Fin 3)
  · have hc := hClear 1 (by rw [hn]; decide)
    exact ⟨2, hc⟩
  · have hc := hClear 0 hn
    exact ⟨1, hc⟩

/-- Simultaneous private columns with a search bound independent of every
rod's normal length. All actual terminal projections are protected, and
the column footprints have positive prescribed outer margins even when
the original terminals touch the boundary. -/
theorem exists_columns {κ ι : Type} (I : Finset κ) (J : Finset ι)
    (T : κ → HalfOpenLatticeBox 2) (R : ι → HalfOpenLatticeBox 3) (normal : ι → Fin 3)
    (B : HalfOpenLatticeBox 2) (N K M width a gap margin : ℕ)
    (hM : 0 < M) (hN : I.card ≤ N) (hK : J.card ≤ K)
    (hT : ∀ t ∈ I, (T t).IsNestedIn B)
    (hFat : ∀ t ∈ I, ∀ j, (a : ℤ) ≤ (T t).upper j - (T t).lower j)
    (hWidth : ∀ t ∈ I, ∀ j, (T t).upper j - (T t).lower j ≤ (width : ℤ))
    (hRodWidth : ∀ r ∈ J, ∀ j, j ≠ normal r → (R r).upper j - (R r).lower j ≤ (width : ℤ))
    (hRoom : ∀ j, 2 * (lookupWidth N (N + K) M width a gap : ℤ) + a + 2 * margin ≤ B.upper j - B.lower j) :
    ∃ q : κ → Site 2,
      (∀ t ∈ I, ∀ j, B.lower j + (margin : ℤ) ≤ q t j ∧
        q t j + (a : ℤ) + margin ≤ B.upper j ∧
        |q t j - (T t).lower j| ≤ (lookupWidth N (N + K) M width a gap : ℤ) + margin ∧
        Int.ModEq (M : ℤ) (q t j) ((T t).lower j)) ∧
      (∀ t ∈ I, ∀ s ∈ I, ∀ j, corridorClear a gap (T s) j (q t j)) ∧
      (∀ s ∈ I, ∀ t ∈ I, s ≠ t → ∀ j,
        q s j + (a : ℤ) + gap ≤ q t j ∨ q t j + (a : ℤ) + gap ≤ q s j) ∧
      ∀ t ∈ I, ∀ r ∈ J, ∀ start height,
        (tailPrismBox start height (square a (q t))).SeparatedBy (R r) gap := by
  classical
  let F := forbidden I J normal
  let O := obstacle T R
  have hCount (j : Fin 2) : (F j).card ≤ N + K := by
    dsimp [F, forbidden]
    rw [Finset.card_disjSum]
    exact Nat.add_le_add hN ((Finset.card_le_card (Finset.filter_subset _ _)).trans hK)
  have hBounds (j : Fin 2) (i : κ ⊕ ι) (hi : i ∈ F j) :
      (O i).upper j - (O i).lower j ≤ (width : ℤ) := by
    cases i with
    | inl t =>
      have ht : t ∈ I := Finset.inl_mem_disjSum.mp hi
      exact hWidth t ht j
    | inr r =>
      have hr := Finset.mem_filter.mp (Finset.inr_mem_disjSum.mp hi)
      exact hRodWidth r hr.1 j.succ hr.2.symm
  have hAnchor (t : κ) (ht : t ∈ I) (j : Fin 2) :
      B.lower j ≤ (T t).lower j ∧ (T t).lower j + (a : ℤ) ≤ B.upper j := by
    have hn := hT t ht j
    have hf := hFat t ht j
    omega
  obtain ⟨q, hQ, hPair⟩ := exists_private_columns I F O N (N + K) M width a gap margin hM hN
    hCount hBounds B (fun t => (T t).lower) (fun t => (T t).lower) hAnchor hRoom
  refine ⟨q, ?_, ?_, hPair, ?_⟩
  · intro t ht j
    exact ⟨(hQ t ht j).1, (hQ t ht j).2.1, (hQ t ht j).2.2.1, (hQ t ht j).2.2.2.1⟩
  · intro t ht s hs j
    exact (hQ t ht j).2.2.2.2 (.inl s) (Finset.inl_mem_disjSum.mpr hs)
  · intro t ht r hr start height
    apply column_avoids_rod a gap (q t) (R r) (normal r) ?_ start height
    intro j hj
    exact (hQ t ht j).2.2.2.2 (.inr r)
      (Finset.inr_mem_disjSum.mpr (Finset.mem_filter.mpr ⟨hr, hj⟩))

end ContinuousRectangleTilings.RodPrivateColumns
