import Theorems.RectangleTilingsWidePlatePhaseWindow
import Theorems.RectangleTilingsPhaseProjectedBoxGeometry

/-! Construct the full phase-ready carrier family from its actual
wide stationary boxes and the bounded outer caps. -/

set_option autoImplicit false
set_option maxHeartbeats 3600000
noncomputable section

namespace ContinuousRectangleTilings

theorem TwoAxisCondition.exists_alignWideProjectedFamily_forCaps_four
    {P : Finset (Box 4)} (hP : TwoAxisCondition P) (M : ℕ+)
    (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)) :
    ∃ C : ℕ, ∀ {ι κ : Type} (A : HalfOpenLatticeBox 3) (B : ι → HalfOpenLatticeBox 3)
      (I : Finset ι) (N : κ → HalfOpenLatticeBox 3) (J : Finset κ)
      (movie : Fin 4) (axis : Fin 3) (own : ι → Fin 3) (time : ℤ) (height : ℕ)
      (lo hi phase depth wide wall gap native : ℤ),
      C ≤ height → wide ≤ (height : ℤ) → (M : ℕ) ∣ height → 0 ≤ depth → 0 ≤ wide → 0 ≤ wall → 0 ≤ gap →
      A.lower axis ≤ lo → hi ≤ A.upper axis → lo ≤ hi →
      lo - A.lower axis ≤ depth → A.upper axis - hi ≤ depth →
      lo ≡ phase [ZMOD (M : ℤ)] → hi ≡ phase [ZMOD (M : ℤ)] →
      let grow := (C : ℤ) + (M : ℤ)
      (∀ p ∈ I, (B p).IsNestedIn A ∧
        (∀ j, (C : ℤ) ≤ (B p).upper j - (B p).lower j) ∧
        (∀ j, wide + 2 * depth + 1 ≤ (B p).upper j - (B p).lower j) ∧
        (∀ j ≠ own p, (M : ℤ) ∣ (B p).upper j - (B p).lower j) ∧
        (∀ j, ((B p).lower j = A.lower j ∨ depth + grow + wall ≤ (B p).lower j - A.lower j) ∧
          ((B p).upper j = A.upper j ∨ depth + grow + wall ≤ A.upper j - (B p).upper j)) ∧
        (∀ j, A.lower j < (B p).lower j ∨ (B p).upper j < A.upper j)) →
      ((I : Set ι).Pairwise fun p q => (B p).SeparatedBy (B q) (gap + grow + grow)) →
      (∀ p ∈ I, ∀ q ∈ J, (B p).SeparatedBy (N q) (native + grow)) →
      ∃ E : ι → HalfOpenLatticeBox 3,
        (∀ p ∈ I, (E p).IsNestedIn A ∧ (B p).IsNestedIn (E p) ∧
          max lo ((E p).lower axis) ≡ phase [ZMOD (M : ℤ)] ∧
          min hi ((E p).upper axis) ≡ phase [ZMOD (M : ℤ)] ∧
          (∃ j ≠ axis, (M : ℤ) ∣ (E p).upper j - (E p).lower j) ∧
          let F := phaseNormalClip (E p) axis lo hi
          F.IsNestedIn (A.axisSlab axis lo hi) ∧ (∀ j, wide ≤ F.upper j - F.lower j) ∧
          (∀ j, F.lower j = (A.axisSlab axis lo hi).lower j ∨ wall ≤ F.lower j - (A.axisSlab axis lo hi).lower j) ∧
          (∀ j, F.upper j = (A.axisSlab axis lo hi).upper j ∨ wall ≤ (A.axisSlab axis lo hi).upper j - F.upper j)) ∧
        (∀ p ∈ I, let full := projectedLatticeBox (extrudedBox movie time height A) (movie.succAbove axis)
          let plate := projectedLatticeBox (extrudedBox movie time height (E p)) (movie.succAbove axis)
          plate.IsNestedIn full ∧ (∀ j, wide ≤ plate.upper j - plate.lower j) ∧
          (∀ j, (plate.lower j = full.lower j ∨ wall ≤ plate.lower j - full.lower j) ∧
            (plate.upper j = full.upper j ∨ wall ≤ full.upper j - plate.upper j)) ∧
          ProjectedRodExterior.NonspanningTwo full plate) ∧
        ((I : Set ι).Pairwise fun p q => (E p).SeparatedBy (E q) gap) ∧
        (∀ p ∈ I, ∀ q ∈ J, (E p).SeparatedBy (N q) native) ∧
        FiniteRegionTiling P (extrudedRegion movie time height
          ((I.biUnion fun p => (E p).finsetCells) \ (I.biUnion fun p => (B p).finsetCells))) := by
  obtain ⟨C, align⟩ := hP.exists_alignProjectedContinuingFamily_four M hM
  refine ⟨C, ?_⟩
  intro ι κ A B I N J movie axis own time height lo hi phase depth wide wall gap native
    hC hHeight hPeriod hD hWide hWall hGap hLo hHi hOrder hLoCap hHiCap hPL hPU grow hRaw hApart hAvoid
  have hGrow : 0 ≤ grow := by dsimp only [grow]; positivity
  have hReady (p : ι) (hp : p ∈ I) : (B p).IsNestedIn A ∧
      (∀ j, (C : ℤ) ≤ (B p).upper j - (B p).lower j) ∧
      (∀ j ≠ own p, (M : ℤ) ∣ (B p).upper j - (B p).lower j) ∧
      (B p).lower axis < hi ∧ lo < (B p).upper axis ∧
      ((B p).lower axis ≤ lo ∨ grow + wall ≤ (B p).lower axis - lo) ∧
      (hi ≤ (B p).upper axis ∨ grow + wall ≤ hi - (B p).upper axis) := by
    obtain ⟨hNest, hMin, hFat, hShort, hWalls, _⟩ := hRaw p hp
    obtain ⟨hML, hMR, hLD, hRD⟩ := (A.prealign_phaseWindow (B p) axis lo hi depth grow wall
      hD hGrow hWall hNest hLo hHi hLoCap hHiCap (by have h := hFat axis; omega)
      (hWalls axis).1 (hWalls axis).2)
    exact ⟨hNest, hMin, hShort, hML, hMR, hLD, hRD⟩
  obtain ⟨E, hSelected, hApartE, hAvoidE, hTiling⟩ :=
    align A B I N J movie axis own time height lo hi phase wall gap native hC hPeriod hWall hGap
      hLo hHi hOrder hPL hPU hReady hApart hAvoid
  have hSides (p : ι) (hp : p ∈ I) (j : Fin 3) (hj : j ≠ axis) :
      (wide ≤ (E p).upper j - (E p).lower j) ∧
      ((E p).lower j = A.lower j ∨ wall ≤ (E p).lower j - A.lower j) ∧
      ((E p).upper j = A.upper j ∨ wall ≤ A.upper j - (E p).upper j) ∧
      (A.lower j < (E p).lower j ∨ (E p).upper j < A.upper j) := by
    obtain ⟨_, _, _, _, _, _, _, _, hSame⟩ := hSelected p hp
    obtain ⟨_, _, hFat, _, hWalls, hSpan⟩ := hRaw p hp
    rw [(hSame j hj).1, (hSame j hj).2]
    have hLower : wall ≤ depth + grow + wall := by omega
    exact ⟨by have h := hFat j; omega, (hWalls j).1.imp id hLower.trans, (hWalls j).2.imp id hLower.trans, hSpan j⟩
  refine ⟨E, ?_, ?_, hApartE, hAvoidE, hTiling⟩
  · intro p hp
    obtain ⟨hIn, hExt, hl, hu, _, _, hCutL, hCutR, hSame⟩ := hSelected p hp
    obtain ⟨_, _, hFat, hShort, _, _⟩ := hRaw p hp
    have hW' : wide + 2 * depth ≤ (E p).upper axis - (E p).lower axis := by
      have h := hFat axis
      obtain ⟨g, _, k⟩ := hExt axis
      omega
    refine ⟨hIn, hExt, hl, hu, ?_, ?_⟩
    · have someHelper : ∀ i j : Fin 3, ∃ k : Fin 3, k ≠ i ∧ k ≠ j := by decide
      obtain ⟨j, hj, hj'⟩ := someHelper axis (own p)
      exact ⟨j, hj, by rw [(hSame j hj).1, (hSame j hj).2]; exact hShort j hj'⟩
    · exact A.fat_phaseNormalClip (E p) axis lo hi depth wide wall hD hWide hIn hLo hHi hLoCap hHiCap
        hW' (fun j hj => (hSides p hp j hj).1) (fun j hj => (hSides p hp j hj).2.1)
        (fun j hj => (hSides p hp j hj).2.2.1) (hCutL.imp id LT.lt.le) (hCutR.imp id LT.lt.le)
  · intro p hp
    exact projected_stationary_phase_geometry A (E p) movie axis time height wide wall (hSelected p hp).1 hHeight
      (fun j hj => (hSides p hp j hj).1)
      (fun j hj => ⟨(hSides p hp j hj).2.1, (hSides p hp j hj).2.2.1⟩)
      (fun j hj => (hSides p hp j hj).2.2.2)

end ContinuousRectangleTilings