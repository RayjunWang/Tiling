import Theorems.RectangleTilingsProjectedForeignFamily

/-! Preserve the far wall of every actual source while constructing
its positive late-width projected enclosure. -/

set_option autoImplicit false
set_option maxHeartbeats 3200000
noncomputable section
namespace ContinuousRectangleTilings

theorem TwoAxisCondition.exists_wideProjectedNonspanningFamily_four
    {P : Finset (Box 4)} (hP : TwoAxisCondition P) (M : ℕ+)
    (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)) :
    ∃ C : ℕ, ∀ {ι κ : Type} (A : HalfOpenLatticeBox 3) (B : ι → HalfOpenLatticeBox 3)
      (I : Finset ι) (D : κ → HalfOpenLatticeBox 3) (J : Finset κ)
      (movie : Fin 4) (own : ι → Fin 3) (start : ℤ) (height bound floor : ℕ)
      (wall sep native : ℤ),
      C ≤ height → (M : ℕ) ∣ height → 0 ≤ wall → 0 ≤ sep →
      (∀ p ∈ I, (B p).IsNestedIn A ∧ ∀ j, (C : ℤ) ≤ (B p).upper j - (B p).lower j) →
      (∀ p ∈ I, (M : ℤ) ∣ (B p).upper (own p) - (B p).lower (own p)) →
      (∀ p ∈ I, ∀ j ≠ own p, (B p).upper j - (B p).lower j ≤ (bound : ℤ)) →
      (∀ p ∈ I, ((B p).lower (own p) = A.lower (own p) ∨ (C : ℤ) ≤ (B p).lower (own p) - A.lower (own p)) ∧
        ((B p).upper (own p) = A.upper (own p) ∨ (C : ℤ) ≤ A.upper (own p) - (B p).upper (own p))) →
      let budget := C + floor + (M : ℕ)
      let reach := wall + 2 * (budget : ℤ)
      (∀ j, ((max floor bound + 4 * budget : ℕ) : ℤ) ≤ A.upper j - A.lower j) →
      (∀ p ∈ I, ∀ j ≠ own p, ((B p).lower j = A.lower j ∨ reach ≤ (B p).lower j - A.lower j) ∧
        ((B p).upper j = A.upper j ∨ reach ≤ A.upper j - (B p).upper j)) →
      (∀ p ∈ I, reach ≤ (B p).lower (own p) - A.lower (own p) ∨
        reach ≤ A.upper (own p) - (B p).upper (own p)) →
      (∀ j, (bound : ℤ) + reach + reach < A.upper j - A.lower j) →
      ((I : Set ι).Pairwise fun p q => (B p).SeparatedBy (B q) (sep + reach + reach)) →
      (∀ p ∈ I, ∀ q ∈ J, (B p).SeparatedBy (D q) (native + reach)) →
      ∃ E : ι → HalfOpenLatticeBox 3,
        (∀ p ∈ I, (E p).IsNestedIn A ∧ (B p).IsNestedIn (E p) ∧
          (∀ j, (floor : ℤ) ≤ (E p).upper j - (E p).lower j) ∧
          ProjectedRodExterior.NonspanningTwo A (E p) ∧
          ∀ j, ((E p).lower j = A.lower j ∨ wall < (E p).lower j - A.lower j) ∧
            ((E p).upper j = A.upper j ∨ wall < A.upper j - (E p).upper j)) ∧
        (∀ p ∈ I, ∀ j, A.lower j < (E p).lower j ∨ (E p).upper j < A.upper j) ∧
        (∀ p ∈ I, ∀ j, (B p).lower j - (E p).lower j < reach ∧
          (E p).upper j - (B p).upper j < reach) ∧
        (∀ p ∈ I, ∀ j ≠ own p, (M : ℤ) ∣ (E p).upper j - (E p).lower j) ∧
        ((I : Set ι).Pairwise fun p q => (E p).SeparatedBy (E q) sep) ∧
        (∀ p ∈ I, ∀ q ∈ J, (E p).SeparatedBy (D q) native) ∧
        FiniteRegionTiling P (extrudedRegion movie start height
          ((I.biUnion fun p => (E p).finsetCells) \ (I.biUnion fun p => (B p).finsetCells))) := by
  obtain ⟨C, pad⟩ := hP.exists_wideProjectedForeignFamily_four_with_bounds M hM
  refine ⟨C, ?_⟩
  intro ι κ A B I D J movie own start height bound floor wall sep native hH hHP hWall hSep hNest
    hPeriod hShort hNormal budget reach hAmbient hLateral hFar hBound hApart hNative
  obtain ⟨E, hCover, hReach, hPeriods, hSepE, hProtect, hFill⟩ :=
    pad A B I D J movie own start height bound floor wall sep native hH hHP hWall hSep hNest
      hPeriod hShort hNormal hAmbient hLateral hApart hNative
  refine ⟨E, hCover, ?_, hReach, hPeriods, hSepE, hProtect, hFill⟩
  intro p hp j
  have h := hReach p hp j
  by_cases hj : j = own p
  · subst j
    rcases hFar p hp with hl | hu
    · exact Or.inl (by omega)
    · exact Or.inr (by omega)
  · have hW := hShort p hp j hj
    have hA := hBound j
    omega

end ContinuousRectangleTilings
