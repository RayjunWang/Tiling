import Theorems.RectangleTilingsPhaseReadyContinuingPlates
import Theorems.RectangleTilingsProtectedNonspanningForeignFamily

/-! Construct the phase-aligned continuing plates from raw stationary
lanes. The two positive enlargements restore the exact raw union. -/

set_option autoImplicit false
set_option maxHeartbeats 6500000
noncomputable section

namespace ContinuousRectangleTilings

open scoped Classical

theorem TwoAxisCondition.exists_phaseReadyRawContinuingFamily_four
    {P : Finset (Box 4)} (hP : TwoAxisCondition P) (M : ℕ+)
    (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)) :
    ∃ wideMinimum alignMinimum : ℕ,
    ∀ {ι κ : Type} (A : HalfOpenLatticeBox 3) (B : ι → HalfOpenLatticeBox 3)
      (I : Finset ι) (N : κ → HalfOpenLatticeBox 3) (J : Finset κ)
      (movie : Fin 4) (axis : Fin 3) (own : ι → Fin 3) (time : ℤ) (height : ℕ)
      (bound floor wall capDepth sep native : ℕ) (lo hi phase : ℤ),
    let alignReach := alignMinimum + (M : ℕ)
    let intermediateWall := capDepth + alignReach + wall
    let intermediateWidth := max alignMinimum (floor + 2 * capDepth + 1)
    let nearBudget := wideMinimum + intermediateWidth + (M : ℕ)
    let nearReach := (intermediateWall : ℤ) + 2 * (nearBudget : ℤ)
    wideMinimum ≤ height → alignMinimum ≤ height → floor ≤ height →
    (M : ℕ) ∣ height → A.lower axis ≤ lo → hi ≤ A.upper axis → lo ≤ hi →
    lo - A.lower axis ≤ (capDepth : ℤ) → A.upper axis - hi ≤ (capDepth : ℤ) →
    lo ≡ phase [ZMOD (M : ℤ)] → hi ≡ phase [ZMOD (M : ℤ)] →
    (∀ p ∈ I, (B p).IsNestedIn A ∧ ∀ j, (wideMinimum : ℤ) ≤ (B p).upper j - (B p).lower j) →
    (∀ p ∈ I, (M : ℤ) ∣ (B p).upper (own p) - (B p).lower (own p)) →
    (∀ p ∈ I, ∀ j ≠ own p, (B p).upper j - (B p).lower j ≤ (bound : ℤ)) →
    (∀ p ∈ I, ((B p).lower (own p) = A.lower (own p) ∨
        (wideMinimum : ℤ) ≤ (B p).lower (own p) - A.lower (own p)) ∧
      ((B p).upper (own p) = A.upper (own p) ∨
        (wideMinimum : ℤ) ≤ A.upper (own p) - (B p).upper (own p))) →
    (∀ j, ((max intermediateWidth bound + 4 * nearBudget : ℕ) : ℤ) ≤ A.upper j - A.lower j) →
    (∀ p ∈ I, ∀ j ≠ own p,
      ((B p).lower j = A.lower j ∨ nearReach ≤ (B p).lower j - A.lower j) ∧
      ((B p).upper j = A.upper j ∨ nearReach ≤ A.upper j - (B p).upper j)) →
    (∀ p ∈ I, nearReach ≤ (B p).lower (own p) - A.lower (own p) ∨
      nearReach ≤ A.upper (own p) - (B p).upper (own p)) →
    (∀ j, (bound : ℤ) + nearReach + nearReach < A.upper j - A.lower j) →
    ((I : Set ι).Pairwise fun p q => (B p).SeparatedBy (B q)
      ((sep : ℤ) + 2 * (alignReach : ℤ) + nearReach + nearReach)) →
    (∀ p ∈ I, ∀ q ∈ J, (B p).SeparatedBy (N q) ((native : ℤ) + (alignReach : ℤ) + nearReach)) →
    ∃ E : ι → HalfOpenLatticeBox 3,
      (∀ p ∈ I, (E p).IsNestedIn A ∧ (B p).IsNestedIn (E p) ∧
        max lo ((E p).lower axis) ≡ phase [ZMOD (M : ℤ)] ∧
        min hi ((E p).upper axis) ≡ phase [ZMOD (M : ℤ)] ∧
        ∃ j ≠ axis, (M : ℤ) ∣ (E p).upper j - (E p).lower j) ∧
      (∀ p ∈ I, let full := projectedLatticeBox (extrudedBox movie time height A) (movie.succAbove axis)
        let plate := projectedLatticeBox (extrudedBox movie time height (E p)) (movie.succAbove axis)
        plate.IsNestedIn full ∧ (∀ j, (floor : ℤ) ≤ plate.upper j - plate.lower j) ∧
        (∀ j, (plate.lower j = full.lower j ∨ (wall : ℤ) ≤ plate.lower j - full.lower j) ∧
          (plate.upper j = full.upper j ∨ (wall : ℤ) ≤ full.upper j - plate.upper j)) ∧
        ProjectedRodExterior.NonspanningTwo full plate) ∧
      ((I : Set ι).Pairwise fun p q => (E p).SeparatedBy (E q) (sep : ℤ)) ∧
      (∀ p ∈ I, ∀ q ∈ J, (E p).SeparatedBy (N q) (native : ℤ)) ∧
      FiniteRegionTiling P (extrudedRegion movie time height
        ((I.biUnion fun p => (E p).finsetCells) \ (I.biUnion fun p => (B p).finsetCells))) := by
  obtain ⟨wideMinimum, widen⟩ := hP.exists_wideProjectedNonspanningFamily_four M hM
  obtain ⟨alignMinimum, align⟩ := hP.exists_alignWideProjectedFamily_forCaps_four M hM
  refine ⟨wideMinimum, alignMinimum, ?_⟩
  intro ι κ A B I N J movie axis own time height bound floor wall capDepth sep native lo hi phase
    alignReach intermediateWall intermediateWidth nearBudget nearReach hWide hAlign hH hPeriod
    hLo hHi hOrder hDepthL hDepthU hPhaseL hPhaseU hNest hNormal hWidth hContact hAmbient hLateral hFar
    hBound hApart hNative
  let gap : ℤ := (sep : ℤ) + 2 * (alignReach : ℤ)
  let guard : ℤ := (native : ℤ) + (alignReach : ℤ)
  have hGap : 0 ≤ gap := by dsimp only [gap]; positivity
  obtain ⟨D, hD, hNoSpan, _, hShort, hApartD, hNativeD, hWiden⟩ :=
    widen A B I N J movie own time height bound intermediateWidth (intermediateWall : ℤ) gap guard
      hWide hPeriod (Int.natCast_nonneg _) hGap hNest hNormal hWidth hContact hAmbient hLateral hFar hBound hApart hNative
  have hAlignReady (p : ι) (hp : p ∈ I) :
      (D p).IsNestedIn A ∧ (∀ j, (alignMinimum : ℤ) ≤ (D p).upper j - (D p).lower j) ∧
      (∀ j, (floor : ℤ) + 2 * (capDepth : ℤ) + 1 ≤ (D p).upper j - (D p).lower j) ∧
      (∀ j ≠ own p, (M : ℤ) ∣ (D p).upper j - (D p).lower j) ∧
      (∀ j, ((D p).lower j = A.lower j ∨ (capDepth : ℤ) + ((alignMinimum : ℤ) + (M : ℤ)) + (wall : ℤ) ≤
          (D p).lower j - A.lower j) ∧
        ((D p).upper j = A.upper j ∨ (capDepth : ℤ) + ((alignMinimum : ℤ) + (M : ℤ)) + (wall : ℤ) ≤
          A.upper j - (D p).upper j)) ∧
      (∀ j, A.lower j < (D p).lower j ∨ (D p).upper j < A.upper j) := by
    obtain ⟨hIn, _, hEnough, _, hWalls⟩ := hD p hp
    have hMin : (alignMinimum : ℤ) ≤ intermediateWidth := Int.ofNat_le.mpr (le_max_left _ _)
    have hFat : ((floor + 2 * capDepth + 1 : ℕ) : ℤ) ≤ intermediateWidth := Int.ofNat_le.mpr (le_max_right _ _)
    push_cast at hFat
    refine ⟨hIn, fun j => hMin.trans (hEnough j), fun j => hFat.trans (hEnough j),
      hShort p hp, ?_, hNoSpan p hp⟩
    intro j
    have hy : (capDepth : ℤ) + ((alignMinimum : ℤ) + (M : ℤ)) + (wall : ℤ) = (intermediateWall : ℤ) := by
      dsimp only [intermediateWall, alignReach]
      push_cast
      ring
    rw [hy]
    exact ⟨(hWalls j).1.imp id LT.lt.le, (hWalls j).2.imp id LT.lt.le⟩
  have hSepD : (I : Set ι).Pairwise fun p q => (D p).SeparatedBy (D q)
      ((sep : ℤ) + ((alignMinimum : ℤ) + (M : ℤ)) + ((alignMinimum : ℤ) + (M : ℤ))) := by
    intro p hp q hq hne
    have h := hApartD hp hq hne
    have he : gap = (sep : ℤ) + ((alignMinimum : ℤ) + (M : ℤ)) + ((alignMinimum : ℤ) + (M : ℤ)) := by
      dsimp only [gap, alignReach]
      push_cast
      ring
    exact he ▸ h
  have hGuardD (p : ι) (hp : p ∈ I) (q : κ) (hq : q ∈ J) :
      (D p).SeparatedBy (N q) ((native : ℤ) + ((alignMinimum : ℤ) + (M : ℤ))) := by
    simpa only [guard, alignReach, Nat.cast_add] using hNativeD p hp q hq
  obtain ⟨E, hE, hProjected, hSep, hProtect, hAligned⟩ :=
    align A D I N J movie axis own time height lo hi phase capDepth floor wall sep native hAlign
      (Int.ofNat_le.mpr hH) hPeriod (Int.natCast_nonneg _) (Int.natCast_nonneg _)
      (Int.natCast_nonneg _) (Int.natCast_nonneg _) hLo hHi hOrder hDepthL hDepthU hPhaseL hPhaseU
      hAlignReady hSepD hGuardD
  let raw := I.biUnion fun p => (B p).finsetCells
  let inner := I.biUnion fun p => (D p).finsetCells
  let outer := I.biUnion fun p => (E p).finsetCells
  have hR : raw ⊆ inner := by
    apply Finset.biUnion_subset.mpr
    intro p hp u hu
    exact Finset.mem_biUnion.mpr ⟨p, hp, (hD p hp).2.1.finsetCells_subset hu⟩
  have hN : inner ⊆ outer := by
    apply Finset.biUnion_subset.mpr
    intro p hp u hu
    exact Finset.mem_biUnion.mpr ⟨p, hp, (hE p hp).2.1.finsetCells_subset hu⟩
  have hPieces : extrudedRegion movie time height (inner \ raw) ∪ extrudedRegion movie time height (outer \ inner) =
      extrudedRegion movie time height (outer \ raw) := by
    ext u
    simp only [Finset.mem_union, mem_extrudedRegion, Finset.mem_sdiff]
    constructor
    · rintro (⟨hlo, hhi, hin, hnot⟩ | ⟨hlo, hhi, hout, hnot⟩)
      · exact ⟨hlo, hhi, hN hin, hnot⟩
      · exact ⟨hlo, hhi, hout, fun h => hnot (hR h)⟩
    · rintro ⟨hlo, hhi, hout, hnot⟩
      by_cases hin : movie.removeNth u ∈ inner
      · exact Or.inl ⟨hlo, hhi, hin, hnot⟩
      · exact Or.inr ⟨hlo, hhi, hout, hin⟩
  have hSplit : Disjoint (inner \ raw) (outer \ inner) :=
    Finset.disjoint_left.mpr fun _ hu hv => (Finset.mem_sdiff.mp hv).2 (Finset.mem_sdiff.mp hu).1
  refine ⟨E, ?_, hProjected, hSep, hProtect, hPieces ▸ hWiden.union hAligned
    (extrudedRegion_disjoint _ _ _ hSplit)⟩
  intro p hp
  obtain ⟨hA, hDE, hl, hu, hHelper, _⟩ := hE p hp
  have hBD := (hD p hp).2.1
  exact ⟨hA, fun j => ⟨(hDE j).1.trans (hBD j).1, (hBD j).2.1, (hBD j).2.2.trans (hDE j).2.2⟩, hl, hu, hHelper⟩

end ContinuousRectangleTilings

