import Theorems.RectangleTilingsCapLeadTopologyRegistry

/-! The whole-stem registry keeps the actual near-corner envelope of
the positive relay. Literal envelope separation therefore protects all
derived wall-turn collars without bounding either long direction. -/

set_option autoImplicit false
set_option maxHeartbeats 500000
noncomputable section

namespace ContinuousRectangleTilings

open TerminalEscapes SparseDetours

theorem capEscapeTopologyCell_transverse_nested (C E : HalfOpenLatticeBox 2) (q : Site 2)
    (cut z : ℤ) (height wide lead : ℕ) (upper lowerWall : Bool)
    (hOriginal : ∀ v, (RodPrivateColumns.transverse
      (capEscapeLeadCell C q cut z height wide lead upper lowerWall v)).IsNestedIn E) :
    ∀ v, (RodPrivateColumns.transverse
      (capEscapeTopologyCell C q cut z height wide lead upper lowerWall v)).IsNestedIn E := by
  intro v
  fin_cases v
  · exact hOriginal 0
  · exact hOriginal 1
  · intro j
    fin_cases j
    · exact hOriginal 2 0
    · have hw : (0 : ℤ) ≤ wide := Int.natCast_nonneg _
      cases lowerWall
      · have h2 := hOriginal 2 1
        have h3 := hOriginal 3 1
        change E.lower 1 ≤ q 1 + (wide : ℤ) ∧ q 1 + (wide : ℤ) ≤ C.lower 1 ∧ C.lower 1 ≤ E.upper 1 at h2
        change E.lower 1 ≤ q 1 ∧ q 1 ≤ q 1 + (wide : ℤ) ∧ q 1 + (wide : ℤ) ≤ E.upper 1 at h3
        change E.lower 1 ≤ q 1 ∧ q 1 ≤ C.lower 1 ∧ C.lower 1 ≤ E.upper 1
        exact ⟨h3.1, by omega, h2.2.2⟩
      · have h2 := hOriginal 2 1
        have h3 := hOriginal 3 1
        change E.lower 1 ≤ C.upper 1 ∧ C.upper 1 ≤ q 1 ∧ q 1 ≤ E.upper 1 at h2
        change E.lower 1 ≤ q 1 ∧ q 1 ≤ q 1 + (wide : ℤ) ∧ q 1 + (wide : ℤ) ≤ E.upper 1 at h3
        change E.lower 1 ≤ C.upper 1 ∧ C.upper 1 ≤ q 1 + (wide : ℤ) ∧ q 1 + (wide : ℤ) ≤ E.upper 1
        exact ⟨h2.1, by omega, h3.2.2⟩
  · exact hOriginal 3

theorem separatedBy_of_transverse_envelopes (R S : HalfOpenLatticeBox 3)
    (E F : HalfOpenLatticeBox 2) (gap : ℤ)
    (hR : (RodPrivateColumns.transverse R).IsNestedIn E)
    (hS : (RodPrivateColumns.transverse S).IsNestedIn F) (hSep : E.SeparatedBy F gap) :
    R.SeparatedBy S gap := by
  obtain ⟨j, h⟩ := hSep
  have hr := hR j
  have hs := hS j
  refine ⟨j.succ, ?_⟩
  change E.lower j ≤ R.lower j.succ ∧ R.lower j.succ ≤ R.upper j.succ ∧ R.upper j.succ ≤ E.upper j at hr
  change F.lower j ≤ S.lower j.succ ∧ S.lower j.succ ≤ S.upper j.succ ∧ S.upper j.succ ≤ F.upper j at hs
  rcases h with h | h
  · exact Or.inl (by omega)
  · exact Or.inr (by omega)

end ContinuousRectangleTilings
