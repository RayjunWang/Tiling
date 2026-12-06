import Theorems.RectangleTilingsCentralForeignChart
import Theorems.RectangleTilingsMarkedChartHoleFamilies
import Theorems.RectangleTilingsBottomPeriodicArrayStage

/-! Positive bottom slabs through actual coarse and foreign-annular charts. -/

set_option autoImplicit false
set_option maxHeartbeats 3700000
noncomputable section

namespace ContinuousRectangleTilings

open scoped Classical
open ProjectedArray
open ProjectedRodExterior

/-- Construct the actual mixed chart before installing its bounded
native old fragments. Foreign rods have no upper side bound. The
remaining coarse-chart hypotheses, including long-axis endpoint
clearance, are kept literal rather than inferred from short-axis gaps. -/
theorem TwoAxisCondition.exists_uniform_wrappedBottomChart_four {P : Finset (Box 4)}
    (hP : TwoAxisCondition P) (movie : Fin 4) :
    ∃ D : ℕ, 0 < D ∧ ∀ (M : ℕ+) (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)), D ≤ (M : ℕ) →
    ∃ minimum : ℕ, 0 < minimum ∧ ∀ N oldCount oldBound : ℕ,
    ∃ fat clearance C : ℕ, 0 < fat ∧ 0 < clearance ∧ 0 < C ∧ 27 * fat < C ∧
    ∀ {V ι : Type} [Fintype V] (B : HalfOpenLatticeBox 3) (W : V → HalfOpenLatticeBox 3)
      (I : Finset ι) (R : ι → HalfOpenLatticeBox 3),
    ((2 * (Fintype.card V + I.card) + 2) * (2 * (Fintype.card V + I.card) + 2)) ^ 3 + 27 * I.card ≤ N →
    (∀ j, (C : ℤ) ≤ B.upper j - B.lower j) →
    (∀ v, HasRegularEndpoints B C (W v)) → (∀ v, (W v).IsNestedIn B) →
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
    ∃ A : ExteriorFatChart fat (B.finsetCells \
      ((Finset.univ.biUnion fun v => (W v).finsetCells) ∪ I.biUnion fun r => (R r).finsetCells)),
    A.count ≤ N ∧
    ∀ {κ : Type} [Fintype κ] (mark : κ → Fin A.count) (nativeCount : κ → ℕ)
      (nativeHole : ∀ i, Fin (nativeCount i) → HalfOpenLatticeBox 3),
      Function.Injective mark → (∀ i, nativeCount i ≤ oldCount) →
      (∀ i p, (nativeHole i p).IsNestedIn (A.cell (mark i))) →
      (∀ i p j, (minimum : ℤ) ≤ (nativeHole i p).upper j - (nativeHole i p).lower j ∧
        (nativeHole i p).upper j - (nativeHole i p).lower j ≤ (oldBound : ℤ)) →
      (∀ i p, A.HoleClear clearance (mark i) (nativeHole i p)) →
      (∀ i, Pairwise fun p q => (nativeHole i p).SeparatedBy (nativeHole i q) (clearance : ℤ)) →
      let native := Finset.univ.biUnion fun i => Finset.univ.biUnion fun p => (nativeHole i p).finsetCells
      let reserved := ((Finset.univ.biUnion fun v => (W v).finsetCells) ∪
        I.biUnion (fun r => (R r).finsetCells)) ∪ native
      finiteRegionCharge (ContinuousRectangleTilings.deleteAxisPalette P movie) (B.finsetCells \ reserved) = 0 →
      ∀ (start : ℤ) (height scale : ℕ), (M : ℕ) ∣ height →
        PositiveArrayStage B.finsetCells (ArrayBoundary.empty P movie scale) (ArrayBoundary.empty P movie scale)
          (extrudedRegion movie start height reserved) start height := by
  obtain ⟨D, hD, compile⟩ := (hP.deleteAxisPalette movie).exists_positiveMarkedFaceHoleFamilies_three
  refine ⟨D, hD, fun M hM hDM => ?_⟩
  have hProjected (R : Box 3) (hR : R ∈ ContinuousRectangleTilings.deleteAxisPalette P movie) (j : Fin 3) :
      (R j : ℕ) ∣ (M : ℕ) := by
    obtain ⟨Q, hQ, rfl⟩ := Finset.mem_image.mp hR
    exact hM Q hQ (movie.succAbove j)
  obtain ⟨minimum, hMinimum, compile⟩ := compile M hProjected hDM
  refine ⟨minimum, hMinimum, fun N oldCount oldBound => ?_⟩
  obtain ⟨fat, clearance, hFat, hClearance, compile⟩ := compile N oldCount oldBound
  let C := 27 * fat + 1
  have hC : 0 < C := by dsimp only [C]; omega
  have hWide : 27 * fat < C := by dsimp only [C]; omega
  refine ⟨fat, clearance, C, hFat, hClearance, hC, hWide, ?_⟩
  intro V ι inst B W I R hCount hB hWEndpoints hWNest hConnected hNonempty hRNest hInner hNonspan
    hLower hUpper hPair hClear
  obtain ⟨A, hACount⟩ := exists_centralForeignChart fat C hFat hC hWide B W I R hB hWEndpoints
    hConnected hNonempty hRNest hInner hNonspan hLower hUpper hPair hClear
  have hAN : A.count ≤ N := hACount.trans hCount
  refine ⟨A, hAN, ?_⟩
  intro κ inst mark nativeCount nativeHole hInj hNativeCount hNativeNest hNativeWidth hNativeClear hNativeSep
    native reserved hZero start height scale hPeriod
  have hRegion :
      (B.finsetCells \ ((Finset.univ.biUnion fun v => (W v).finsetCells) ∪
        I.biUnion fun r => (R r).finsetCells)) \ native = B.finsetCells \ reserved := by
    ext u
    simp only [reserved, Finset.mem_sdiff, Finset.mem_union]
    tauto
  have hProjectedTile := compile A mark nativeCount nativeHole hInj hAN hNativeCount hNativeNest hNativeWidth
    hNativeClear hNativeSep (hRegion.symm ▸ hZero)
  rw [hRegion] at hProjectedTile
  have hReserved : reserved ⊆ B.finsetCells := by
    intro u hu
    rcases Finset.mem_union.mp hu with hu | hu
    · rcases Finset.mem_union.mp hu with hu | hu
      · obtain ⟨v, _, hv⟩ := Finset.mem_biUnion.mp hu
        exact (hWNest v).finsetCells_subset hv
      · obtain ⟨r, hr, hu⟩ := Finset.mem_biUnion.mp hu
        exact (hRNest r hr).finsetCells_subset hu
    · obtain ⟨i, _, hu⟩ := Finset.mem_biUnion.mp hu
      obtain ⟨p, _, hu⟩ := Finset.mem_biUnion.mp hu
      exact Finset.sdiff_subset (A.cell_subset _ ((hNativeNest i p).finsetCells_subset hu))
  exact PositiveArrayStage.empty_of_projected_tiling B.finsetCells reserved start height hReserved
    (fun Q hQ => (hM Q hQ movie).trans hPeriod) hProjectedTile

end ContinuousRectangleTilings
