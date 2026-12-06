import Theorems.RectangleTilingsAlignedProjectedContinuingPlate

/-! Align continuing plates as a family and fill the actual new collars. -/

set_option autoImplicit false
set_option maxHeartbeats 3100000
noncomputable section

namespace ContinuousRectangleTilings

theorem TwoAxisCondition.exists_alignProjectedContinuingFamily_four {P : Finset (Box 4)}
    (hP : TwoAxisCondition P) (M : ℕ+)
    (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)) :
    ∃ C : ℕ, ∀ {ι κ : Type} (A : HalfOpenLatticeBox 3) (B : ι → HalfOpenLatticeBox 3)
      (I : Finset ι) (N : κ → HalfOpenLatticeBox 3) (J : Finset κ)
      (movie : Fin 4) (axis : Fin 3) (own : ι → Fin 3) (time : ℤ) (height : ℕ)
      (first last phase wall gap native : ℤ),
      C ≤ height → (M : ℕ) ∣ height → 0 ≤ wall → 0 ≤ gap →
      A.lower axis ≤ first → last ≤ A.upper axis → first ≤ last →
      first ≡ phase [ZMOD (M : ℤ)] → last ≡ phase [ZMOD (M : ℤ)] →
      let grow := (C : ℤ) + (M : ℤ)
      (∀ p ∈ I, (B p).IsNestedIn A ∧ (∀ j, (C : ℤ) ≤ (B p).upper j - (B p).lower j) ∧
        (∀ j ≠ own p, (M : ℤ) ∣ (B p).upper j - (B p).lower j) ∧
        (B p).lower axis < last ∧ first < (B p).upper axis ∧
        ((B p).lower axis ≤ first ∨ grow + wall ≤ (B p).lower axis - first) ∧
        (last ≤ (B p).upper axis ∨ grow + wall ≤ last - (B p).upper axis)) →
      ((I : Set ι).Pairwise fun p q => (B p).SeparatedBy (B q) (gap + grow + grow)) →
      (∀ p ∈ I, ∀ q ∈ J, (B p).SeparatedBy (N q) (native + grow)) →
      ∃ E : ι → HalfOpenLatticeBox 3,
        (∀ p ∈ I, (E p).IsNestedIn A ∧ (B p).IsNestedIn (E p) ∧
          max first ((E p).lower axis) ≡ phase [ZMOD (M : ℤ)] ∧
          min last ((E p).upper axis) ≡ phase [ZMOD (M : ℤ)] ∧
          ((E p).lower axis < first → (E p).lower axis = (B p).lower axis) ∧
          (last < (E p).upper axis → (E p).upper axis = (B p).upper axis) ∧
          ((E p).lower axis ≤ first ∨ wall < (E p).lower axis - first) ∧
          (last ≤ (E p).upper axis ∨ wall < last - (E p).upper axis) ∧
          ∀ j ≠ axis, (E p).lower j = (B p).lower j ∧ (E p).upper j = (B p).upper j) ∧
        ((I : Set ι).Pairwise fun p q => (E p).SeparatedBy (E q) gap) ∧
        (∀ p ∈ I, ∀ q ∈ J, (E p).SeparatedBy (N q) native) ∧
        FiniteRegionTiling P (extrudedRegion movie time height
          ((I.biUnion fun p => (E p).finsetCells) \ (I.biUnion fun p => (B p).finsetCells))) := by
  classical
  obtain ⟨C, align⟩ := hP.exists_alignProjectedContinuingPlate_four M hM
  refine ⟨C, ?_⟩
  intro ι κ A B I N J movie axis own time height first last phase wall gap native hH hDiv hWall hGap
    hFirst hLast hWindow hFP hLP grow hOld hApart hOther
  have hExists (p : ↥I) :
      ∃ R : HalfOpenLatticeBox 3, R.IsNestedIn A ∧ (B p.val).IsNestedIn R ∧
        max first (R.lower axis) ≡ phase [ZMOD (M : ℤ)] ∧
        min last (R.upper axis) ≡ phase [ZMOD (M : ℤ)] ∧
        (R.lower axis < first → R.lower axis = (B p.val).lower axis) ∧
        (last < R.upper axis → R.upper axis = (B p.val).upper axis) ∧
        (R.lower axis ≤ first ∨ wall < R.lower axis - first) ∧
        (last ≤ R.upper axis ∨ wall < last - R.upper axis) ∧
        (∀ j ≠ axis, R.lower j = (B p.val).lower j ∧ R.upper j = (B p.val).upper j) ∧
        (∀ j, (B p.val).lower j - R.lower j < grow ∧ R.upper j - (B p.val).upper j < grow) ∧
        FiniteRegionTiling P (extrudedRegion movie time height (R.finsetCells \ (B p.val).finsetCells)) := by
    obtain ⟨hn, hw, hPeriod, hl, hu, hLow, hHi⟩ := hOld p.val p.property
    have existsHelper : ∀ g k : Fin 3, ∃ j : Fin 3, g ≠ j ∧ j ≠ k := by decide
    obtain ⟨helper, he, hOwn⟩ := existsHelper axis (own p.val)
    have hLower : (B p.val).lower axis ≤ first ∨ grow ≤ (B p.val).lower axis - first :=
      hLow.imp id (fun h => by omega)
    have hUpper : last ≤ (B p.val).upper axis ∨ grow ≤ last - (B p.val).upper axis :=
      hHi.imp id (fun h => by omega)
    obtain ⟨R, hRA, hBR, hLPhase, hUPhase, hKeepL, hKeepU, hSides, hWidth, hFill⟩ :=
      align A (B p.val) movie axis helper time height first last phase he hDiv hH (hPeriod helper hOwn)
        (fun j _ => hw j) hn hFirst hLast hWindow hFP hLP hl hu hLower hUpper
    refine ⟨R, hRA, hBR, hLPhase, hUPhase, hKeepL, hKeepU, ?_, ?_, hSides, hWidth, hFill⟩
    · rcases hLow with hLow | hLow
      · left
        exact (hBR axis).1.trans hLow
      · right
        have hh : (B p.val).lower axis - R.lower axis < grow := (hWidth axis).1
        omega
    · rcases hHi with hHi | hHi
      · left
        exact hHi.trans (hBR axis).2.2
      · right
        have hh : R.upper axis - (B p.val).upper axis < grow := (hWidth axis).2
        omega
  choose pick hPick using hExists
  let E (p : ι) : HalfOpenLatticeBox 3 := if hp : p ∈ I then pick ⟨p, hp⟩ else B p
  have hE (p : ι) (hp : p ∈ I) : E p = pick ⟨p, hp⟩ := dif_pos hp
  have hWithin (p : ι) (hp : p ∈ I) (j : Fin 3) :
      (B p).lower j - (E p).lower j ≤ grow ∧ (E p).upper j - (B p).upper j ≤ grow := by
    rw [hE p hp]
    have hh := (hPick ⟨p, hp⟩).2.2.2.2.2.2.2.2.2.1 j
    exact ⟨hh.1.le, hh.2.le⟩
  have hSep : (I : Set ι).Pairwise fun p q => (E p).SeparatedBy (E q) gap :=
    fun p hp q hq hne => (hApart hp hq hne).of_bounded_expansions (hWithin p hp) (hWithin q hq)
  refine ⟨E, ?_, hSep, ?_, FiniteRegionTiling.projectedForeign_shell_family movie time height I B E ?_ ?_ ?_⟩
  · intro p hp
    rw [hE p hp]
    obtain ⟨ha, hb, hc, hd, he, hf, hg, hh, hi, _, _⟩ := hPick ⟨p, hp⟩
    exact ⟨ha, hb, hc, hd, he, hf, hg, hh, hi⟩
  · intro p hp q hq
    have h : (B p).SeparatedBy (N q) (native + grow + 0) := by simpa only [add_zero] using hOther p hp q hq
    exact h.of_bounded_expansions (hWithin p hp) (fun j => by simp)
  · intro p hp
    rw [hE p hp]
    exact (hPick ⟨p, hp⟩).2.1
  · intro p hp q hq hne
    exact (hSep hp hq hne).disjoint_finsetCells hGap
  · intro p hp
    rw [hE p hp]
    obtain ⟨_, _, _, _, _, _, _, _, _, _, h⟩ := hPick ⟨p, hp⟩
    exact h

end ContinuousRectangleTilings