import Theorems.RectangleTilingsNativeLeadRoomFamily

/-! Actual bounded normal neighborhoods for the two-step lead placement. -/
set_option autoImplicit false
set_option maxHeartbeats 2200000
noncomputable section

namespace ContinuousRectangleTilings

open RectilinearNetworkSkeleton

def nativeWideLeadGuard (R : HalfOpenLatticeBox 3) (reflected : Bool) (reach : ℕ) : HalfOpenLatticeBox 3 :=
  R.axisSlab 2 (if reflected then R.lower 2 - (reach : ℤ) else R.lower 2)
    (if reflected then R.upper 2 else R.upper 2 + (reach : ℤ))

theorem nativeWideLeadGuard_bounds (R : HalfOpenLatticeBox 3) (reflected : Bool) (reach : ℕ) (j : Fin 3) :
    let G := nativeWideLeadGuard R reflected reach
    R.lower j - (reach : ℤ) ≤ G.lower j ∧ G.lower j ≤ R.lower j ∧
      R.upper j ≤ G.upper j ∧ G.upper j ≤ R.upper j + (reach : ℤ) := by
  intro G
  have h := Int.natCast_nonneg reach
  by_cases hj : j = 2
  · subst j
    cases reflected <;> simp [G, nativeWideLeadGuard, HalfOpenLatticeBox.axisSlab]
  · simp [G, nativeWideLeadGuard, HalfOpenLatticeBox.axisSlab, Function.update_of_ne hj]

theorem nativeWideLeadGuard_nested (R B : HalfOpenLatticeBox 3) (reflected : Bool) (reach : ℕ)
    (hRB : R.IsNestedIn B)
    (hRoom : if reflected then (reach : ℤ) ≤ R.lower 2 - B.lower 2 else (reach : ℤ) ≤ B.upper 2 - R.upper 2) :
    (nativeWideLeadGuard R reflected reach).IsNestedIn B := by
  intro j
  have h := hRB j
  have hp := Int.natCast_nonneg reach
  by_cases hj : j = 2
  · subst j
    cases reflected <;> simp [nativeWideLeadGuard, HalfOpenLatticeBox.axisSlab] at hRoom ⊢ <;> omega
  · simpa [nativeWideLeadGuard, HalfOpenLatticeBox.axisSlab, Function.update_of_ne hj] using h

/-- The lead uses a literal guard computed before any new label is
selected. Physical allowance on the selected side and the common
finite exclusion count suffice for every allocated room and tube. -/
theorem exists_nativeWideLeadRoomFamily_in_ambient {I : Type} [Fintype I]
    (B : HalfOpenLatticeBox 3) (R : I → HalfOpenLatticeBox 3) (T minimum : ℕ)
    (old : I → Site 3) (reflected : I → Bool) (used : Finset ℤ)
    (hT : 0 < T) (hNest : ∀ i, (R i).IsNestedIn B)
    (hTangent : ∀ i j, j ≠ (2 : Fin 3) →
      (R i).lower j ≤ (placedGridRoom T (old i)).lower j ∧
      (placedGridRoom T (old i)).upper j ≤ (R i).upper j) :
    let reach := minimum + (used.card + Fintype.card I + 1) * (4 * T) + 3 * T
    let guard (i : I) := nativeWideLeadGuard (R i) (reflected i) reach
    (∀ i, if reflected i then (reach : ℤ) ≤ (R i).lower 2 - B.lower 2
      else (reach : ℤ) ≤ B.upper 2 - (R i).upper 2) →
    (∀ i, (guard i).IsNestedIn B) ∧
    ∃ q : I → Site 3, Function.Injective (fun i => q i 2) ∧ ∀ i,
      q i 2 ∉ used ∧
      (∀ j ≠ (2 : Fin 3), q i j = old i j) ∧
      (placedGridRoom T (q i)).IsNestedIn (guard i) ∧
      (nativeWideLeadTube (R i) T (q i) (reflected i) false).IsNestedIn (guard i) ∧
      (minimum : ℤ) ≤ (nativeWideLeadEnds (R i) T (q i) (reflected i)).2 -
        (nativeWideLeadEnds (R i) T (q i) (reflected i)).1 := by
  intro reach guard hDepth
  refine ⟨fun i => nativeWideLeadGuard_nested (R i) B (reflected i) reach (hNest i) (hDepth i), ?_⟩
  apply exists_nativeWideLeadRoomFamily_avoiding guard R T minimum old reflected used hT
  · intro i j
    have h := nativeWideLeadGuard_bounds (R i) (reflected i) reach j
    exact ⟨h.2.1, (hNest i j).2.1, h.2.2.1⟩
  · intro i j hj
    simpa [guard, nativeWideLeadGuard, HalfOpenLatticeBox.axisSlab, Function.update_of_ne hj] using hTangent i j hj
  · intro i
    change (if reflected i then (reach : ℤ) ≤ (R i).lower 2 - (guard i).lower 2
      else (reach : ℤ) ≤ (guard i).upper 2 - (R i).upper 2)
    cases hs : reflected i <;> simp [guard, nativeWideLeadGuard, HalfOpenLatticeBox.axisSlab, hs]

/-- A prescribed physical gap already keeps the full grown lead
guards apart. The bound depends on the frozen normal search range. -/
theorem nativeWideLeadGuard_separated {R S : HalfOpenLatticeBox 3} (side side' : Bool)
    (reach reach' clearance : ℕ) (hGap : R.SeparatedBy S ((reach + reach' + clearance : ℕ) : ℤ)) :
    (nativeWideLeadGuard R side reach).SeparatedBy (nativeWideLeadGuard S side' reach') (clearance : ℤ) := by
  obtain ⟨j, h | h⟩ := hGap
  all_goals
    have hR := nativeWideLeadGuard_bounds R side reach j
    have hS := nativeWideLeadGuard_bounds S side' reach' j
    push_cast at h
  · exact ⟨j, Or.inl (by omega)⟩
  · exact ⟨j, Or.inr (by omega)⟩

end ContinuousRectangleTilings
