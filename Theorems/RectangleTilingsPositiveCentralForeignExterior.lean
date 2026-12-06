import Theorems.RectangleTilingsCentralForeignChart
import Theorems.RectangleTilingsPositiveExteriorFatChart

/-! Positive filling of the central exterior with raw foreign carriers. -/

set_option autoImplicit false
set_option maxHeartbeats 2500000
noncomputable section

namespace ContinuousRectangleTilings

open TerminalEscapes ProjectedRodExterior

theorem TwoAxisCondition.exists_positiveCentralForeignExterior_three {P : Finset (Box 3)}
    (hP : TwoAxisCondition P) (NW NR : ℕ) :
    ∃ fat : ℕ, 0 < fat ∧ ∀ C : ℕ, 0 < C → 27 * fat < C →
      ∀ {V ι : Type} [Fintype V] (B : HalfOpenLatticeBox 3) (W : V → HalfOpenLatticeBox 3)
        (I : Finset ι) (R : ι → HalfOpenLatticeBox 3),
      Fintype.card V ≤ NW → I.card ≤ NR →
      (∀ j, (C : ℤ) ≤ B.upper j - B.lower j) →
      (∀ v, HasRegularEndpoints B C (W v)) →
      RegionPathConnected LatticeUnitAdjacent
        (B.cells \ ((Finset.univ.biUnion fun v => (W v).finsetCells) : Set (Site 3))) →
      (B.finsetCells \ Finset.univ.biUnion (fun v => (W v).finsetCells)).Nonempty →
      (∀ r ∈ I, (R r).IsNestedIn B) →
      (∀ r ∈ I, ∀ j, (C : ℤ) ≤ (R r).upper j - (R r).lower j) →
      (∀ r ∈ I, NonspanningTwo B (R r)) →
      (∀ r ∈ I, ∀ j, (R r).lower j = B.lower j ∨ 4 * (C : ℤ) ≤ (R r).lower j - B.lower j) →
      (∀ r ∈ I, ∀ j, (R r).upper j = B.upper j ∨ 4 * (C : ℤ) ≤ B.upper j - (R r).upper j) →
      ((I : Set ι).Pairwise fun r t => (R r).SeparatedBy (R t) (6 * (C : ℤ) + 1)) →
      (∀ r ∈ I, ∀ v, (R r).SeparatedBy (W v) (3 * (C : ℤ) + 1)) →
      finiteRegionCharge P (B.finsetCells \
        ((Finset.univ.biUnion fun v => (W v).finsetCells) ∪ I.biUnion fun r => (R r).finsetCells)) = 0 →
      FiniteRegionTiling P (B.finsetCells \
        ((Finset.univ.biUnion fun v => (W v).finsetCells) ∪ I.biUnion fun r => (R r).finsetCells)) := by
  let bound := ((2 * (NW + NR) + 2) * (2 * (NW + NR) + 2)) ^ 3 + 27 * NR
  obtain ⟨fat, hFat, hFill⟩ := hP.exists_positiveExteriorFatChart_three bound
  refine ⟨fat, hFat, ?_⟩
  intro C hC hWide V ι inst B W I R hNW hNR hB hWEndpoints hWConnected hWNonempty
    hNest hInner hNonspan hLower hUpper hPair hClear hZero
  obtain ⟨A, hCount⟩ := exists_centralForeignChart fat C hFat hC hWide B W I R hB hWEndpoints
    hWConnected hWNonempty hNest hInner hNonspan hLower hUpper hPair hClear
  apply hFill A (hCount.trans ?_) hZero
  dsimp [bound]
  gcongr <;> omega

end ContinuousRectangleTilings
