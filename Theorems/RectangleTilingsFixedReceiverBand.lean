import Theorems.RectangleTilingsNeutralShellThree

/-! Positive fixed receiver bands require only their common normal period. -/

set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section

namespace ContinuousRectangleTilings

theorem TwoAxisCondition.exists_fixedReceiverBand_threshold_three {P : Finset (Box 3)}
    (hP : TwoAxisCondition P) (M : ℕ) (hM : ∀ R ∈ P, ∀ i, (R i : ℕ) ∣ M) :
    ∃ cutoff : ℕ, ∀ (outer inner : HalfOpenLatticeBox 3) (axis : Fin 3),
      inner.IsNestedIn outer →
      (∀ j, (cutoff : ℤ) ≤ outer.upper j - outer.lower j) →
      (∀ j, (cutoff : ℤ) ≤ inner.upper j - inner.lower j) →
      (∀ j, inner.lower j - outer.lower j = 0 ∨ (cutoff : ℤ) ≤ inner.lower j - outer.lower j) →
      (∀ j, outer.upper j - inner.upper j = 0 ∨ (cutoff : ℤ) ≤ outer.upper j - inner.upper j) →
      inner.lower axis = outer.lower axis → inner.upper axis = outer.upper axis →
      (M : ℤ) ∣ outer.upper axis - outer.lower axis →
      FiniteRegionTiling P (outer.finsetCells \ inner.finsetCells) := by
  obtain ⟨c, hfill₀⟩ := hP.exists_periodicAxisBoxTiling_threshold_three M hM
  let cutoff := c + 1
  have hCutoff : (0 : ℤ) < cutoff := Int.natCast_pos.mpr (Nat.succ_pos c)
  have hfill (B : HalfOpenLatticeBox 3) (hB : ∀ j, (cutoff : ℤ) ≤ B.upper j - B.lower j)
      (hD : ∃ j, (M : ℤ) ∣ B.upper j - B.lower j) : FiniteRegionTiling P B.finsetCells :=
    hfill₀ B (fun j => (Int.ofNat_le.mpr (Nat.le_succ c)).trans (hB j)) hD
  refine ⟨cutoff, fun outer inner axis hNested hOuter hInner hLower hUpper hLo hHi hPeriod => ?_⟩
  apply finiteRegionTiling_shell_of_slabs hNested
  intro j side
  have hGap : (shellSlab outer inner j side).upper j - (shellSlab outer inner j side).lower j = 0 ∨
      (cutoff : ℤ) ≤ (shellSlab outer inner j side).upper j - (shellSlab outer inner j side).lower j := by
    rw [shellSlab_normal_width]
    cases side
    · exact hLower j
    · exact hUpper j
  rcases hGap with hZero | hWide
  · have he : (shellSlab outer inner j side).finsetCells = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro u hu
      have hh := ((shellSlab outer inner j side).mem_finsetCells_iff u).mp hu j
      omega
    rw [he]
    exact FiniteRegionTiling.empty P
  · have hj : j ≠ axis := by
      intro he
      subst j
      rw [shellSlab_normal_width, hLo, hHi] at hWide
      cases side <;> simp only [Bool.false_eq_true, if_false, if_true, sub_self] at hWide <;> omega
    apply hfill (shellSlab outer inner j side)
    · intro k
      by_cases hk : k = j
      · subst k
        exact hWide
      · rw [shellSlab_transverse_width outer inner hk side]
        split
        · exact hInner k
        · exact hOuter k
    · refine ⟨axis, ?_⟩
      rw [shellSlab_transverse_width outer inner hj.symm side, hLo, hHi]
      split <;> exact hPeriod

end ContinuousRectangleTilings
