import Theorems.RectangleTilingsFixedGridContinuingGeometry
import Theorems.RectangleTilingsSelectedLiteralPhaseWindow

/-! Select the real continuing enclosure catalogue before the native
spine. Its registry can contain all literal parked terminal footprints
and all original physical owners. Both cap contacts and arbitrary long
raw normal spans are retained.
-/

set_option autoImplicit false
set_option maxHeartbeats 10000000
noncomputable section

namespace ContinuousRectangleTilings
open scoped Classical

structure MiddleContinuingCatalogue {ι κ : Type} (P : Finset (Box 4)) (M : ℕ+) (movie : Fin 4)
    (A : HalfOpenLatticeBox 3) (I : Finset ι) (raw : ι → HalfOpenLatticeBox 3)
    (J : Finset κ) (registered : κ → HalfOpenLatticeBox 3) (r : CollectorPhaseGroup M)
    {pad : ℕ} (window : SelectedLiteralPhaseWindow A r pad) (time : ℤ) (height C fine registeredGap : ℕ) where
  E : ι → HalfOpenLatticeBox 3
  contains : ∀ p ∈ I, (raw p).IsNestedIn (E p)
  phased : ∀ p ∈ I, (E p).IsNestedIn A ∧
    max window.start ((E p).lower r.1) ≡ window.start [ZMOD (M : ℤ)] ∧
    min window.finish ((E p).upper r.1) ≡ window.start [ZMOD (M : ℤ)] ∧
    ∃ j ≠ r.1, (M : ℤ) ∣ (E p).upper j - (E p).lower j
  targetGeometry : ∀ p ∈ I, (E p).IsNestedIn A ∧
    (∀ j ≠ r.1, (C : ℤ) ≤ (E p).upper j - (E p).lower j) ∧
    (∀ j ≠ r.1, ((E p).lower j = A.lower j ∨ 4 * (C : ℤ) ≤ (E p).lower j - A.lower j) ∧
      ((E p).upper j = A.upper j ∨ 4 * (C : ℤ) ≤ A.upper j - (E p).upper j)) ∧
    (∀ j ≠ r.1, A.lower j < (E p).lower j ∨ (E p).upper j < A.upper j)
  grid : ∀ p ∈ I, ∀ j ≠ r.1,
    (E p).lower j ∈ wallTrimmedGridCuts (A.lower j) (A.upper j) (A.lower j) fine ∧
    (E p).upper j ∈ wallTrimmedGridCuts (A.lower j) (A.upper j) (A.lower j) fine
  pair : (I : Set ι).Pairwise fun p q => (E p).SeparatedBy (E q) (6 * (C : ℤ) + 1)
  avoids : ∀ p ∈ I, ∀ q ∈ J, (E p).SeparatedBy (registered q) (registeredGap : ℤ)
  raw_subset : (I.biUnion fun p => (raw p).finsetCells) ⊆ (I.biUnion fun p => (E p).finsetCells)
  shell : FiniteRegionTiling P (extrudedRegion movie time height
    ((I.biUnion fun p => (E p).finsetCells) \ (I.biUnion fun p => (raw p).finsetCells)))

theorem TwoAxisCondition.exists_middleContinuingCatalogue_beforeSpine_four {P : Finset (Box 4)}
    (hP : TwoAxisCondition P) (M : ℕ+) (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)) :
    ∃ cutoff : ℕ, 0 < cutoff ∧ ∀ C fine : ℕ, 0 < fine → (M : ℕ) ∣ fine → 4 * C ≤ fine →
    ∀ {ι κ : Type} (A : HalfOpenLatticeBox 3) (I : Finset ι) (raw : ι → HalfOpenLatticeBox 3)
      (own helper : ι → Fin 3) (J : Finset κ) (registered : κ → HalfOpenLatticeBox 3)
      (movie : Fin 4) (r : CollectorPhaseGroup M) (pad : ℕ) (window : SelectedLiteralPhaseWindow A r pad)
      (time : ℤ) (height bound registeredGap : ℕ),
    let growth := cutoff + 2 * fine
    cutoff ≤ height → (M : ℕ) ∣ height →
    (∀ j ≠ r.1, (fine : ℤ) ≤ A.upper j - A.lower j) →
    (∀ p ∈ I, (raw p).IsNestedIn A) →
    (∀ p ∈ I, ∀ j, (cutoff : ℤ) ≤ (raw p).upper j - (raw p).lower j) →
    (∀ p ∈ I, (M : ℤ) ∣ (raw p).upper (own p) - (raw p).lower (own p)) →
    (∀ p ∈ I, ∀ j ≠ own p, (raw p).upper j - (raw p).lower j ≤ (bound : ℤ)) →
    (∀ p ∈ I, helper p ≠ own p ∧ helper p ≠ r.1 ∧
      A.lower (helper p) < (raw p).lower (helper p) ∧ (raw p).upper (helper p) < A.upper (helper p)) →
    (∀ p ∈ I, ∀ j ≠ r.1, A.lower j < (raw p).lower j ∨ (raw p).upper j < A.upper j) →
    (∀ p ∈ I, ∀ j ≠ r.1,
      ((raw p).lower j = A.lower j ∨ ((cutoff + 3 * fine : ℕ) : ℤ) ≤ (raw p).lower j - A.lower j) ∧
      ((raw p).upper j = A.upper j ∨ ((cutoff + 3 * fine : ℕ) : ℤ) ≤ A.upper j - (raw p).upper j)) →
    (∀ p ∈ I, (raw p).lower r.1 < window.finish ∧ window.start < (raw p).upper r.1) →
    (∀ p ∈ I, (raw p).lower r.1 ≤ window.start ∨ ((cutoff + (M : ℕ) : ℕ) : ℤ) ≤ (raw p).lower r.1 - window.start) →
    (∀ p ∈ I, window.finish ≤ (raw p).upper r.1 ∨ ((cutoff + (M : ℕ) : ℕ) : ℤ) ≤ window.finish - (raw p).upper r.1) →
    ((I : Set ι).Pairwise fun p q => (raw p).SeparatedBy (raw q) ((6 * C + 1 + growth + growth : ℕ) : ℤ)) →
    (∀ p ∈ I, ∀ q ∈ J, (raw p).SeparatedBy (registered q) ((registeredGap + growth : ℕ) : ℤ)) →
    Nonempty (MiddleContinuingCatalogue P M movie A I raw J registered r window time height C fine registeredGap) := by
  obtain ⟨cutoff, hCutoff, build⟩ := hP.exists_fixedMeshContinuingFamily_beforeSpine_four M hM
  refine ⟨cutoff, hCutoff, ?_⟩
  intro C fine hFine hPeriod hFloor ι κ A I raw own helper J registered movie r pad window
    time height bound registeredGap growth hHeight hHPeriod hSpan hNest hWidth hOwn hBound hHelper
    hNonspan hWalls hMeet hLow hHigh hPair hRegistered
  have hFinishPhase : window.finish ≡ window.start [ZMOD (M : ℤ)] := window.finishPhase.trans window.startPhase.symm
  obtain ⟨E, hE, hGrid, _, _, _, hPairE, hAvoid, hRaw, hShell⟩ := build fine hFine hPeriod A movie r.1 A.lower
    time height window.start window.finish window.start bound (6 * C + 1) registeredGap
    I raw own helper J registered hHeight hHPeriod window.startInside window.finishInside window.ordered
    (Int.ModEq.refl _) hFinishPhase hNest hWidth hOwn hBound hHelper hNonspan hWalls hMeet hLow hHigh hPair hRegistered
  have hPositive (p : ι) (hp : p ∈ I) (j : Fin 3) (_hj : j ≠ r.1) : (raw p).lower j < (raw p).upper j := by
    have hp := hWidth p hp j
    have hz := Int.natCast_pos.mpr hCutoff
    omega
  have hGeometry := fixedGridContinuing_targetGeometry A I raw E r.1 A.lower fine C hFine hFloor hSpan hPositive
    (fun p hp => ⟨(hE p hp).1, (hE p hp).2.1⟩) hGrid
  refine ⟨{
    E := E
    contains := fun p hp => (hE p hp).1
    phased := ?_
    targetGeometry := hGeometry
    grid := fun p hp j hj => ⟨(hGrid p hp j hj).1, (hGrid p hp j hj).2.1⟩
    pair := ?_
    avoids := hAvoid
    raw_subset := hRaw
    shell := hShell }⟩
  · intro p hp
    obtain ⟨hIn, hA, hl, hu, _, _, hPer⟩ := hE p hp
    exact ⟨hA, hl, hu, helper p, (hHelper p hp).2.1, hPer⟩
  · simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] using hPairE

end ContinuousRectangleTilings
