import Theorems.RectangleTilingsCutAtlasReadback

/-! Shared cut atlas for finite literal box inventories and their residuals. -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section

namespace ContinuousRectangleTilings

open scoped BigOperators

section

variable {levels : Fin 3 → Finset ℤ} {period : ℕ+} {keep : ℕ}
  (C : ∀ j, FiniteCutCompression (levels j) period keep)

theorem stretch_compressed_cutFamily {ι : Type*} (I : Finset ι) (B : ι → HalfOpenLatticeBox 3)
    (hCuts : ∀ t ∈ I, UsesCuts levels (B t)) :
    stretchRegion (fun j => (C j).stretch) (I.biUnion fun t => (compressCutBox C (B t)).finsetCells) =
      I.biUnion (fun t => (B t).finsetCells) := by
  rw [stretchRegion_biUnion]
  apply Finset.biUnion_congr rfl
  intro t ht
  rw [stretchRegion_box _ (fun j => (C j).mono), stretched_compressCutBox C (B t) (hCuts t ht)]

theorem finiteRegionCharge_compressed_cutFamily_eq {Q : Finset (Box 3)} (hQ : TwoAxisCondition Q)
    (hQPeriod : ∀ R ∈ Q, ∀ j, (R j : ℕ) ∣ (period : ℕ))
    {ι : Type*} (I : Finset ι) (B : ι → HalfOpenLatticeBox 3)
    (hCuts : ∀ t ∈ I, UsesCuts levels (B t))
    (hOrd : ∀ i ∈ I, ∀ j, (B i).lower j ≤ (B i).upper j)
    (hPair : (I : Set ι).PairwiseDisjoint (fun t => (B t).finsetCells)) :
    finiteRegionCharge Q (I.biUnion fun t => (compressCutBox C (B t)).finsetCells) =
      finiteRegionCharge Q (I.biUnion fun t => (B t).finsetCells) := by
  have hPair' : (I : Set ι).PairwiseDisjoint (fun t => (compressCutBox C (B t)).finsetCells) := by
    intro s hs t ht hne
    apply (stretchRegion_disjoint_iff (fun j => (C j).stretch) (fun j => (C j).mono) _ _).mp
    rw [stretchRegion_box _ (fun j => (C j).mono), stretchRegion_box _ (fun j => (C j).mono),
      stretched_compressCutBox C _ (hCuts s hs), stretched_compressCutBox C _ (hCuts t ht)]
    exact hPair hs ht hne
  calc
    _ = ∑ t ∈ I, finiteRegionCharge Q (compressCutBox C (B t)).finsetCells := by
      unfold finiteRegionCharge
      exact Finset.sum_biUnion hPair'
    _ = ∑ t ∈ I, finiteRegionCharge Q (B t).finsetCells := by
      exact Finset.sum_congr rfl fun t ht =>
        finiteRegionCharge_compressCutBox_eq C hQ hQPeriod (hCuts t ht) (hOrd t ht)
    _ = _ := by
      unfold finiteRegionCharge
      exact (Finset.sum_biUnion hPair).symm

/-- Preserve the exact charge of a chart after removing its literal
array inventory. Each deleted box retains its own phase and nesting. -/
theorem ExteriorFatChart.charge_compressCuts_sdiff {Q : Finset (Box 3)} (hQ : TwoAxisCondition Q)
    (hPeriod : ∀ R ∈ Q, ∀ j, (R j : ℕ) ∣ (period : ℕ))
    {fat : ℤ} {region : Finset (Site 3)} (A : ExteriorFatChart fat region)
    (hFat : 0 < fat) (hKeep : fat ≤ keep) (hChartCuts : ∀ v, UsesCuts levels (A.cell v))
    {ι : Type*} (I : Finset ι) (B : ι → HalfOpenLatticeBox 3)
    (hCuts : ∀ t ∈ I, UsesCuts levels (B t))
    (hOrd : ∀ t ∈ I, ∀ j, (B t).lower j ≤ (B t).upper j)
    (hPair : (I : Set ι).PairwiseDisjoint (fun t => (B t).finsetCells))
    (hInside : (I.biUnion fun t => (B t).finsetCells) ⊆ region) :
    let target := Finset.univ.biUnion fun v => (compressCutBox C (A.cell v)).finsetCells
    let holes := I.biUnion fun t => (compressCutBox C (B t)).finsetCells
    finiteRegionCharge Q (target \ holes) =
      finiteRegionCharge Q (region \ I.biUnion (fun t => (B t).finsetCells)) := by
  intro target holes
  have hs : holes ⊆ target := by
    apply (stretchRegion_subset_iff (fun j => (C j).stretch) (fun j => (C j).mono) _ _).mp
    dsimp only [target, holes]
    rw [stretch_compressed_cutFamily C I B hCuts, A.stretch_compressed_chart C hChartCuts]
    exact hInside
  rw [finiteRegionCharge_sdiff_of_subset _ _ _ hs, finiteRegionCharge_sdiff_of_subset _ _ _ hInside]
  exact congrArg₂ (· - ·) (A.charge_compressCuts C hQ hPeriod hFat hKeep hChartCuts)
    (finiteRegionCharge_compressed_cutFamily_eq C hQ hPeriod I B hCuts hOrd hPair)

end

end ContinuousRectangleTilings
