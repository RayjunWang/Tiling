import Theorems.RectangleTilingsMiddleContinuingCatalogue
import Theorems.RectangleTilingsUniformContinuingFamily

/-! Actual continuing enclosures selected before the counted native spine.
Early normal wall gaps are independent of the late mesh. Near walls and
phase cuts are absorbed into the enclosure; the original raw union remains
literal. The full phase-cap and registry metadata are retained. -/

set_option autoImplicit false
set_option maxHeartbeats 15000000
noncomputable section
namespace ContinuousRectangleTilings
open scoped Classical

structure ControlledMiddleContinuingCatalogue {ι κ : Type} (P : Finset (Box 4)) (M : ℕ+)
    (movie : Fin 4) (A : HalfOpenLatticeBox 3) (I : Finset ι) (raw : ι → HalfOpenLatticeBox 3)
    (own : ι → Fin 3) (J : Finset κ) (registered : κ → HalfOpenLatticeBox 3)
    (r : CollectorPhaseGroup M) {pad : ℕ} (window : SelectedLiteralPhaseWindow A r pad)
    (time : ℤ) (height C fine registeredGap loss bound earlyGap : ℕ) where
  data : MiddleContinuingCatalogue P M movie A I raw J registered r window time height C fine registeredGap
  cap : ∀ p ∈ I,
    (((data.E p).upper r.1 ≤ A.lower r.1 ∨ window.start ≤ (data.E p).lower r.1) ∨
      (data.E p).lower r.1 ≤ A.lower r.1 ∧ window.start ≤ (data.E p).upper r.1) ∧
    (((data.E p).upper r.1 ≤ window.finish ∨ A.upper r.1 ≤ (data.E p).lower r.1) ∨
      (data.E p).lower r.1 ≤ window.finish ∧ A.upper r.1 ≤ (data.E p).upper r.1)
  growth : ∀ p ∈ I, ∀ j,
    (raw p).lower j - (data.E p).lower j < (loss : ℤ) ∧
      (data.E p).upper j - (raw p).upper j < (loss : ℤ)
  short_width : ∀ p ∈ I, ∀ j ≠ own p,
    (data.E p).upper j - (data.E p).lower j ≤ ((bound + loss + loss : ℕ) : ℤ)
  short_walls : ∀ p ∈ I, ∀ j ≠ own p,
    A.lower j + ((3 * fine + earlyGap : ℕ) : ℤ) ≤ (data.E p).lower j ∧
      (data.E p).upper j + ((3 * fine + earlyGap : ℕ) : ℤ) ≤ A.upper j

theorem TwoAxisCondition.exists_uniform_controlledMiddleContinuingCatalogue_four {P : Finset (Box 4)}
    (hP : TwoAxisCondition P) :
    ∃ cutoff : ℕ, 0 < cutoff ∧ ∀ (M : ℕ+) (_hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)),
    ∀ C fine : ℕ, 0 < fine → (M : ℕ) ∣ fine → 4 * C ≤ fine →
    ∀ {ι κ : Type} (A : HalfOpenLatticeBox 3) (I : Finset ι) (raw : ι → HalfOpenLatticeBox 3)
      (own helper : ι → Fin 3) (J : Finset κ) (registered : κ → HalfOpenLatticeBox 3)
      (movie : Fin 4) (r : CollectorPhaseGroup M) (pad : ℕ) (window : SelectedLiteralPhaseWindow A r pad)
      (time : ℤ) (height bound registeredGap earlyGap : ℕ),
    let loss := cutoff + 3 * fine + 2 * (pad + (M : ℕ)) + (cutoff + (M : ℕ)) + (M : ℕ) * (cutoff + 1)
    cutoff ≤ height → (M : ℕ) ∣ height →
    (∀ j ≠ r.1, (fine : ℤ) ≤ A.upper j - A.lower j) →
    2 * (((M : ℕ) * (cutoff + 1) : ℕ) : ℤ) ≤ window.finish - window.start →
    (∀ p ∈ I, (raw p).IsNestedIn A) →
    (∀ p ∈ I, ∀ j, (cutoff : ℤ) ≤ (raw p).upper j - (raw p).lower j) →
    (∀ p ∈ I, (M : ℤ) ∣ (raw p).upper (own p) - (raw p).lower (own p)) →
    (∀ p ∈ I, ∀ j ≠ own p, (raw p).upper j - (raw p).lower j ≤ (bound : ℤ)) →
    (∀ p ∈ I, helper p ≠ own p ∧ helper p ≠ r.1) →
    (∀ p ∈ I,
      ((raw p).lower (own p) = A.lower (own p) ∨ (cutoff : ℤ) ≤ (raw p).lower (own p) - A.lower (own p)) ∧
      ((raw p).upper (own p) = A.upper (own p) ∨ (cutoff : ℤ) ≤ A.upper (own p) - (raw p).upper (own p))) →
    (∀ p ∈ I, own p ≠ r.1 →
      ((cutoff + 3 * fine : ℕ) : ℤ) ≤ (raw p).lower (own p) - A.lower (own p) ∨
      ((cutoff + 3 * fine : ℕ) : ℤ) ≤ A.upper (own p) - (raw p).upper (own p)) →
    (∀ p ∈ I, ∀ j ≠ own p,
      ((3 * fine + earlyGap + loss : ℕ) : ℤ) ≤ (raw p).lower j - A.lower j ∧
      ((3 * fine + earlyGap + loss : ℕ) : ℤ) ≤ A.upper j - (raw p).upper j) →
    ((I : Set ι).Pairwise fun p q => (raw p).SeparatedBy (raw q) ((6 * C + 1 + loss + loss : ℕ) : ℤ)) →
    (∀ p ∈ I, ∀ q ∈ J, (raw p).SeparatedBy (registered q) ((registeredGap + loss : ℕ) : ℤ)) →
    Nonempty (ControlledMiddleContinuingCatalogue P M movie A I raw own J registered r window time height
      C fine registeredGap loss bound earlyGap) := by
  obtain ⟨cutoff, hCutoff, build⟩ := hP.exists_uniform_unrestrictedContinuingFamily_four
  refine ⟨cutoff, hCutoff, ?_⟩
  intro M hM C fine hFine hPeriod hFloor ι κ A I raw own helper J registered movie r pad window
    time height bound registeredGap earlyGap loss hHeight hHPeriod hSpan hWindow hNest hWidth hOwn hBound
    hHelper hOwnWall hFarOwn hShortWalls hPair hRegistered
  have hSmall : cutoff + 3 * fine ≤ 3 * fine + earlyGap + loss := by dsimp only [loss]; omega
  have hSmallZ := Int.ofNat_le.mpr hSmall
  have hCutZ := Int.natCast_pos.mpr hCutoff
  have hWall (p : ι) (hp : p ∈ I) (j : Fin 3) :
      ((raw p).lower j = A.lower j ∨ (cutoff : ℤ) ≤ (raw p).lower j - A.lower j) ∧
      ((raw p).upper j = A.upper j ∨ (cutoff : ℤ) ≤ A.upper j - (raw p).upper j) := by
    by_cases h : j = own p
    · subst j
      exact hOwnWall p hp
    · have h := hShortWalls p hp j h
      have hC : (cutoff : ℤ) ≤ ((3 * fine + earlyGap + loss : ℕ) : ℤ) :=
        (Int.ofNat_le.mpr (by omega : cutoff ≤ cutoff + 3 * fine)).trans hSmallZ
      exact ⟨Or.inr (hC.trans h.1), Or.inr (hC.trans h.2)⟩
  have hHelperWall (p : ι) (hp : p ∈ I) :=
    And.intro (hSmallZ.trans (hShortWalls p hp (helper p) (hHelper p hp).1).1)
      (hSmallZ.trans (hShortWalls p hp (helper p) (hHelper p hp).1).2)
  have hHelpers (p : ι) (hp : p ∈ I) : helper p ≠ own p ∧ helper p ≠ r.1 ∧
      A.lower (helper p) < (raw p).lower (helper p) ∧ (raw p).upper (helper p) < A.upper (helper p) := by
    have h := hHelperWall p hp
    have hb : 0 < ((cutoff + 3 * fine : ℕ) : ℤ) := by omega
    exact ⟨(hHelper p hp).1, (hHelper p hp).2, by omega, by omega⟩
  have hFar (p : ι) (hp : p ∈ I) (j : Fin 3) (hj : j ≠ r.1) :
      ((cutoff + 3 * fine : ℕ) : ℤ) ≤ (raw p).lower j - A.lower j ∨
      ((cutoff + 3 * fine : ℕ) : ℤ) ≤ A.upper j - (raw p).upper j := by
    by_cases h : j = own p
    · subst j
      exact hFarOwn p hp hj
    · exact Or.inl (hSmallZ.trans (hShortWalls p hp j h).1)
  have hFinishPhase : window.finish ≡ window.start [ZMOD (M : ℤ)] := window.finishPhase.trans window.startPhase.symm
  obtain ⟨E, hE, hGrid, _, hGrow, hEWidth, hPairE, hAvoid, hRaw, hShell⟩ :=
    build M hM fine hFine hPeriod A movie r.1 A.lower time height window.start window.finish window.start
      bound (6 * C + 1) registeredGap (pad + (M : ℕ)) I raw own helper J registered
      hHeight hHPeriod window.startInside window.finishInside window.ordered (Int.ModEq.refl _) hFinishPhase
      hNest hWidth hOwn hBound hHelpers hWall hHelperWall hFar hWindow
      window.lowerDepth.le window.upperDepth.le hPair hRegistered
  have hPositive (p : ι) (hp : p ∈ I) (j : Fin 3) (_hj : j ≠ r.1) : (raw p).lower j < (raw p).upper j := by
    have hw := hWidth p hp j
    omega
  have hGeometry := fixedGridContinuing_targetGeometry A I raw E r.1 A.lower fine C hFine hFloor hSpan hPositive
    (fun p hp => ⟨(hE p hp).1, (hE p hp).2.1⟩) hGrid
  let data : MiddleContinuingCatalogue P M movie A I raw J registered r window time height C fine registeredGap := {
    E := E
    contains := fun p hp => (hE p hp).1
    phased := fun p hp => ⟨(hE p hp).2.1, (hE p hp).2.2.1, (hE p hp).2.2.2.1,
      helper p, (hHelper p hp).2, (hE p hp).2.2.2.2.2.2⟩
    targetGeometry := hGeometry
    grid := fun p hp j hj => ⟨(hGrid p hp j hj).1, (hGrid p hp j hj).2.1⟩
    pair := by simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] using hPairE
    avoids := hAvoid
    raw_subset := hRaw
    shell := hShell }
  refine ⟨{
    data := data
    cap := fun p hp => ⟨(hE p hp).2.2.2.2.1, (hE p hp).2.2.2.2.2.1⟩
    growth := hGrow
    short_width := hEWidth
    short_walls := ?_ }⟩
  intro p hp j hj
  have hg := hGrow p hp j
  have hw := hShortWalls p hp j hj
  change A.lower j + ((3 * fine + earlyGap : ℕ) : ℤ) ≤ (E p).lower j ∧
    (E p).upper j + ((3 * fine + earlyGap : ℕ) : ℤ) ≤ A.upper j
  push_cast only [Nat.cast_add] at hw ⊢
  omega

end ContinuousRectangleTilings
