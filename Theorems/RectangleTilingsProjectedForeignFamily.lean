import Theorems.RectangleTilingsWideProjectedForeignNormalContacts

/-! Combine the positive foreign collars around an entire protected family
without changing the literal set of foreign holes. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace ContinuousRectangleTilings

theorem FiniteRegionTiling.projectedForeign_shell_family
    {P : Finset (Box 4)} {ι : Type} (movie : Fin 4) (start : ℤ) (height : ℕ)
    (I : Finset ι) (B E : ι → HalfOpenLatticeBox 3)
    (hBE : ∀ p ∈ I, (B p).IsNestedIn (E p))
    (hDis : (I : Set ι).PairwiseDisjoint (fun p => (E p).finsetCells))
    (hLocal : ∀ p ∈ I, FiniteRegionTiling P
      (extrudedRegion movie start height ((E p).finsetCells \ (B p).finsetCells))) :
    FiniteRegionTiling P (extrudedRegion movie start height
      ((I.biUnion fun p => (E p).finsetCells) \ (I.biUnion fun p => (B p).finsetCells))) := by
  let extra (p : ι) := (E p).finsetCells \ (B p).finsetCells
  have hEq : I.biUnion extra =
      (I.biUnion fun p => (E p).finsetCells) \ (I.biUnion fun p => (B p).finsetCells) := by
    ext u
    constructor
    · intro hu
      obtain ⟨p, hp, hu⟩ := Finset.mem_biUnion.mp hu
      obtain ⟨hE, hNB⟩ := Finset.mem_sdiff.mp hu
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨p, hp, hE⟩, ?_⟩
      intro h
      obtain ⟨q, hq, hqB⟩ := Finset.mem_biUnion.mp h
      by_cases he : p = q
      · subst q
        exact hNB hqB
      · exact Finset.disjoint_left.mp (hDis hp hq he) hE ((hBE q hq).finsetCells_subset hqB)
    · intro hu
      obtain ⟨hE, hN⟩ := Finset.mem_sdiff.mp hu
      obtain ⟨p, hp, hpE⟩ := Finset.mem_biUnion.mp hE
      exact Finset.mem_biUnion.mpr ⟨p, hp,
        Finset.mem_sdiff.mpr ⟨hpE, fun hb => hN (Finset.mem_biUnion.mpr ⟨p, hp, hb⟩)⟩⟩
  rw [← hEq, extrudedRegion_biUnion]
  apply FiniteRegionTiling.biUnion
  · intro p hp q hq hn
    apply extrudedRegion_disjoint
    exact (hDis hp hq hn).mono Finset.sdiff_subset Finset.sdiff_subset
  · exact hLocal

theorem TwoAxisCondition.exists_wideProjectedForeignFamily_four_with_bounds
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
      ((I : Set ι).Pairwise fun p q => (B p).SeparatedBy (B q) (sep + reach + reach)) →
      (∀ p ∈ I, ∀ q ∈ J, (B p).SeparatedBy (D q) (native + reach)) →
      ∃ E : ι → HalfOpenLatticeBox 3,
        (∀ p ∈ I, (E p).IsNestedIn A ∧ (B p).IsNestedIn (E p) ∧
          (∀ j, (floor : ℤ) ≤ (E p).upper j - (E p).lower j) ∧
          ProjectedRodExterior.NonspanningTwo A (E p) ∧
          ∀ j, ((E p).lower j = A.lower j ∨ wall < (E p).lower j - A.lower j) ∧
            ((E p).upper j = A.upper j ∨ wall < A.upper j - (E p).upper j)) ∧
        (∀ p ∈ I, ∀ j, (B p).lower j - (E p).lower j < reach ∧
          (E p).upper j - (B p).upper j < reach) ∧
        (∀ p ∈ I, ∀ j ≠ own p, (M : ℤ) ∣ (E p).upper j - (E p).lower j) ∧
        ((I : Set ι).Pairwise fun p q => (E p).SeparatedBy (E q) sep) ∧
        (∀ p ∈ I, ∀ q ∈ J, (E p).SeparatedBy (D q) native) ∧
        FiniteRegionTiling P (extrudedRegion movie start height
          ((I.biUnion fun p => (E p).finsetCells) \ (I.biUnion fun p => (B p).finsetCells))) := by
  obtain ⟨C, pad⟩ := hP.exists_wide_projectedForeignCarrier_with_normal_contacts_four_with_short_periods M hM
  refine ⟨C, ?_⟩
  intro ι κ A B I D J movie own start height bound floor wall sep native hH hHP hWall hSep hNest
    hPeriod hShort hNormal budget reach hAmbient hLateral hApart hNative
  classical
  have choice (p : ↥I) : ∃ E : HalfOpenLatticeBox 3,
      E.IsNestedIn A ∧ (B p.val).IsNestedIn E ∧
      (∀ j, (floor : ℤ) ≤ E.upper j - E.lower j) ∧ ProjectedRodExterior.NonspanningTwo A E ∧
      (∀ j, (E.lower j = A.lower j ∨ wall < E.lower j - A.lower j) ∧
        (E.upper j = A.upper j ∨ wall < A.upper j - E.upper j)) ∧
      (∀ j, (B p.val).lower j - E.lower j < reach ∧ E.upper j - (B p.val).upper j < reach) ∧
      (∀ j ≠ own p.val, (M : ℤ) ∣ E.upper j - E.lower j) ∧
      FiniteRegionTiling P (extrudedRegion movie start height (E.finsetCells \ (B p.val).finsetCells)) := by
    have hn := hNormal p.val p.property
    exact pad A (B p.val) movie (own p.val) start height bound floor wall hH hHP hWall
      (hNest p.val p.property).1 (hNest p.val p.property).2 (hPeriod p.val p.property)
      (hShort p.val p.property) hn.1 hn.2 hAmbient (hLateral p.val p.property)
  choose chosen hc using choice
  let E (p : ι) := if hp : p ∈ I then chosen ⟨p, hp⟩ else B p
  have hE (p : ι) (hp : p ∈ I) : E p = chosen ⟨p, hp⟩ := dif_pos hp
  have hReach (p : ι) (hp : p ∈ I) (j : Fin 3) :
      (B p).lower j - (E p).lower j < reach ∧ (E p).upper j - (B p).upper j < reach := by
    rw [hE p hp]
    exact (hc ⟨p, hp⟩).2.2.2.2.2.1 j
  have hGrow (p : ι) (hp : p ∈ I) (j : Fin 3) :
      (B p).lower j - (E p).lower j ≤ reach ∧ (E p).upper j - (B p).upper j ≤ reach := by
    exact ⟨(hReach p hp j).1.le, (hReach p hp j).2.le⟩
  have hSepE : (I : Set ι).Pairwise fun p q => (E p).SeparatedBy (E q) sep :=
    fun p hp q hq hn => (hApart hp hq hn).of_bounded_expansions (hGrow p hp) (hGrow q hq)
  refine ⟨E, ?_, hReach, ?_, hSepE, ?_, FiniteRegionTiling.projectedForeign_shell_family movie start height I B E ?_ ?_ ?_⟩
  · intro p hp
    rw [hE p hp]
    have h := hc ⟨p, hp⟩
    exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1⟩
  · intro p hp
    rw [hE p hp]
    exact (hc ⟨p, hp⟩).2.2.2.2.2.2.1
  · intro p hp q hq
    have h : (B p).SeparatedBy (D q) (native + reach + 0) := by simpa only [add_zero] using hNative p hp q hq
    exact h.of_bounded_expansions (hGrow p hp) (fun j => by simp only [sub_self, le_refl, and_self])
  · intro p hp
    rw [hE p hp]
    exact (hc ⟨p, hp⟩).2.1
  · intro p hp q hq hn
    exact (hSepE hp hq hn).disjoint_finsetCells hSep
  · intro p hp
    rw [hE p hp]
    exact (hc ⟨p, hp⟩).2.2.2.2.2.2.2

theorem TwoAxisCondition.exists_wideProjectedForeignFamily_four_with_short_periods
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
      ((I : Set ι).Pairwise fun p q => (B p).SeparatedBy (B q) (sep + reach + reach)) →
      (∀ p ∈ I, ∀ q ∈ J, (B p).SeparatedBy (D q) (native + reach)) →
      ∃ E : ι → HalfOpenLatticeBox 3,
        (∀ p ∈ I, (E p).IsNestedIn A ∧ (B p).IsNestedIn (E p) ∧
          (∀ j, (floor : ℤ) ≤ (E p).upper j - (E p).lower j) ∧
          ProjectedRodExterior.NonspanningTwo A (E p) ∧
          ∀ j, ((E p).lower j = A.lower j ∨ wall < (E p).lower j - A.lower j) ∧
            ((E p).upper j = A.upper j ∨ wall < A.upper j - (E p).upper j)) ∧
        (∀ p ∈ I, ∀ j ≠ own p, (M : ℤ) ∣ (E p).upper j - (E p).lower j) ∧
        ((I : Set ι).Pairwise fun p q => (E p).SeparatedBy (E q) sep) ∧
        (∀ p ∈ I, ∀ q ∈ J, (E p).SeparatedBy (D q) native) ∧
        FiniteRegionTiling P (extrudedRegion movie start height
          ((I.biUnion fun p => (E p).finsetCells) \ (I.biUnion fun p => (B p).finsetCells))) := by
  obtain ⟨C, pad⟩ := hP.exists_wideProjectedForeignFamily_four_with_bounds M hM
  refine ⟨C, ?_⟩
  intro ι κ A B I D J movie own start height bound floor wall sep native hH hHP hWall hSep hNest
    hPeriod hShort hNormal budget reach hAmbient hLateral hApart hNative
  obtain ⟨E, hCover, _, hPeriods, hSepE, hProtect, hFill⟩ :=
    pad A B I D J movie own start height bound floor wall sep native hH hHP hWall hSep hNest
      hPeriod hShort hNormal hAmbient hLateral hApart hNative
  exact ⟨E, hCover, hPeriods, hSepE, hProtect, hFill⟩

theorem TwoAxisCondition.exists_wideProjectedForeignFamily_four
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
      ((I : Set ι).Pairwise fun p q => (B p).SeparatedBy (B q) (sep + reach + reach)) →
      (∀ p ∈ I, ∀ q ∈ J, (B p).SeparatedBy (D q) (native + reach)) →
      ∃ E : ι → HalfOpenLatticeBox 3,
        (∀ p ∈ I, (E p).IsNestedIn A ∧ (B p).IsNestedIn (E p) ∧
          (∀ j, (floor : ℤ) ≤ (E p).upper j - (E p).lower j) ∧
          ProjectedRodExterior.NonspanningTwo A (E p) ∧
          ∀ j, ((E p).lower j = A.lower j ∨ wall < (E p).lower j - A.lower j) ∧
            ((E p).upper j = A.upper j ∨ wall < A.upper j - (E p).upper j)) ∧
        ((I : Set ι).Pairwise fun p q => (E p).SeparatedBy (E q) sep) ∧
        (∀ p ∈ I, ∀ q ∈ J, (E p).SeparatedBy (D q) native) ∧
        FiniteRegionTiling P (extrudedRegion movie start height
          ((I.biUnion fun p => (E p).finsetCells) \ (I.biUnion fun p => (B p).finsetCells))) := by
  obtain ⟨C, pad⟩ := hP.exists_wideProjectedForeignFamily_four_with_short_periods M hM
  refine ⟨C, ?_⟩
  intro ι κ A B I D J movie own start height bound floor wall sep native hH hHP hWall hSep hNest
    hPeriod hShort hNormal budget reach hAmbient hLateral hApart hNative
  obtain ⟨E, hCover, _, hSepE, hProtect, hFill⟩ :=
    pad A B I D J movie own start height bound floor wall sep native hH hHP hWall hSep hNest
      hPeriod hShort hNormal hAmbient hLateral hApart hNative
  exact ⟨E, hCover, hSepE, hProtect, hFill⟩

end ContinuousRectangleTilings
