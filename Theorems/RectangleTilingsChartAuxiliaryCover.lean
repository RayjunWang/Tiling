import Theorems.RectangleTilingsCompressedCutFamilies
import Theorems.RectangleTilingsCompressProtectedChart
import Theorems.RectangleTilingsAuxiliaryCutAtlasCover
import Theorems.RectangleTilingsFatStretchedAuxCover
import Theorems.RectangleTilingsFatOuterCapPalette

/-! The cap's auxiliary primitives can come from a connected fat chart
around long stationary exclusions. Only its marked holes are bounded. -/

set_option autoImplicit false
set_option maxHeartbeats 5500000

noncomputable section

namespace ContinuousRectangleTilings

open ProjectedArray

theorem exists_uniform_chartAuxiliaryCover (M : ℕ+) (primitiveWidth : ℕ) :
    ∃ minimum : ℕ, 0 < minimum ∧
      ∀ chartCount oldCount oldBound levelCount : ℕ, ∃ fat clearance limit : ℕ,
      0 < fat ∧ 0 < clearance ∧
      ∀ {region : Finset (Site 3)} (A : ExteriorFatChart fat region)
        (n : Fin A.count → ℕ) (H : ∀ v, Fin (n v) → HalfOpenLatticeBox 3)
        (levels : Fin 3 → Finset ℤ),
      A.count ≤ chartCount → (∀ v, n v ≤ oldCount) →
      (∀ v p, (H v p).IsNestedIn (A.cell v)) →
      (∀ v p j, (minimum : ℤ) ≤ (H v p).upper j - (H v p).lower j ∧
        (H v p).upper j - (H v p).lower j ≤ (oldBound : ℤ)) →
      (∀ v p, A.HoleClear clearance v (H v p)) →
      (∀ v, Pairwise fun p q => (H v p).SeparatedBy (H v q) (clearance : ℤ)) →
      (∀ j, (levels j).card ≤ levelCount) →
      (∀ v, UsesCuts levels (A.cell v)) → (∀ v p, UsesCuts levels (H v p)) →
      let U := region \ Finset.univ.biUnion (fun v => Finset.univ.biUnion fun p => (H v p).finsetCells)
      finiteRegionCharge (periodPalette M) U = 0 →
      ∃ C : AuxiliaryBasePrimitiveCover M primitiveWidth limit U,
        ∀ p j, (primitiveWidth : ℤ) ≤ (C.box p).upper j - (C.box p).lower j := by
  classical
  obtain ⟨Q, period₀, hQ, hM₀, hPeriod₀, hShape, hFatTiles, hIdeal⟩ :=
    exists_fatOuterCapPalette M primitiveWidth
  obtain ⟨D, _, nativeFill⟩ := hQ.exists_positiveExteriorFatChart_faceHoles_three
  let period : ℕ+ := ⟨(period₀ : ℕ) * (D + 1), Nat.mul_pos period₀.pos (Nat.succ_pos _)⟩
  have hD : D ≤ (period : ℕ) := by
    have h := Nat.mul_le_mul_right (D + 1) period₀.pos
    change 1 * (D + 1) ≤ (period : ℕ) at h
    omega
  have hPeriod : ∀ R ∈ Q, ∀ j, (R j : ℕ) ∣ (period : ℕ) :=
    fun R hR j => (hPeriod₀ R hR j).trans (dvd_mul_right _ _)
  have hMP : (M : ℕ) ∣ (period : ℕ) := hM₀.trans (dvd_mul_right _ _)
  obtain ⟨minimum, hMinimum, nativeFill⟩ := nativeFill period hPeriod hD
  refine ⟨minimum, hMinimum, ?_⟩
  intro chartCount oldCount oldBound levelCount
  obtain ⟨fat, clearance, hFat, hClearance, nativeFill⟩ := nativeFill chartCount oldCount oldBound
  let keep := fat + clearance + oldBound + 1
  let cube := compressedCutAtlasCube period keep levelCount
  have hKeep : 0 < keep := by dsimp [keep]; omega
  have hFatKeep : (fat : ℤ) ≤ keep := by dsimp [keep]; omega
  have hClearKeep : clearance ≤ keep := by dsimp [keep]; omega
  have hOldKeep : (oldBound : ℤ) ≤ keep := by dsimp [keep]; omega
  have hFat' := Int.natCast_pos.mpr hFat
  refine ⟨fat, clearance, cube.finsetCells.card, hFat, hClearance, ?_⟩
  intro region A n H levels hCount hn hNest hBounds hClear hSep hLevels hCellCuts hHoleCuts U hZero
  let E (j : Fin 3) := Classical.choice (exists_finiteCutCompression (levels j) period keep hKeep)
  let φ (j : Fin 3) := (E j).stretch
  let base := Finset.univ.biUnion fun v => (compressCutBox E (A.cell v)).finsetCells
  let B : ExteriorFatChart fat base := A.compressCuts E hFat' hFatKeep hCellCuts
  let Y (v : Fin A.count) (p : Fin (n v)) := compressCutBox E (H v p)
  let T := Σ v : Fin A.count, Fin (n v)
  let original (t : T) := H t.1 t.2
  have flat (F : ∀ v, Fin (n v) → HalfOpenLatticeBox 3) :
      (Finset.univ : Finset T).biUnion (fun t => (F t.1 t.2).finsetCells) =
        Finset.univ.biUnion (fun v => Finset.univ.biUnion fun p => (F v p).finsetCells) := by
    ext u
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
    exact ⟨fun ⟨⟨v, p⟩, h⟩ => ⟨v, p, h⟩, fun ⟨v, p, h⟩ => ⟨⟨v, p⟩, h⟩⟩
  have hAllFit : ((Finset.univ : Finset T).biUnion fun t => (original t).finsetCells) ⊆ region := by
    apply Finset.biUnion_subset.mpr
    intro t _
    exact (hNest t.1 t.2).finsetCells_subset.trans (A.cell_subset t.1)
  have hApart : (Set.univ : Set T).PairwiseDisjoint (fun t => (original t).finsetCells) := by
    rintro ⟨v, p⟩ _ ⟨w, q⟩ _ hne
    by_cases hv : v = w
    · subst w
      have hpq : p ≠ q := fun h => hne (by cases h; rfl)
      exact (hSep v hpq).disjoint_finsetCells (Int.natCast_nonneg _)
    · apply Finset.disjoint_left.mpr
      intro x hx hy
      have hx' := ((A.cell v).mem_finsetCells_iff x).mp ((hNest v p).finsetCells_subset hx)
      have hy' := ((A.cell w).mem_finsetCells_iff x).mp ((hNest w q).finsetCells_subset hy)
      exact Set.disjoint_left.mp (A.disjoint hv) hx' hy'
  let U' := base \ Finset.univ.biUnion (fun v => Finset.univ.biUnion fun p => (Y v p).finsetCells)
  have hCharge : finiteRegionCharge Q U' = 0 := by
    have h := A.charge_compressCuts_sdiff E hQ hPeriod hFat' hFatKeep hCellCuts
      (Finset.univ : Finset T) original (fun t _ => hHoleCuts t.1 t.2)
      (fun t _ j => (hNest t.1 t.2 j).2.1) (by simpa only [Finset.coe_univ] using hApart) hAllFit
    change finiteRegionCharge Q (base \ (Finset.univ : Finset T).biUnion fun t => (Y t.1 t.2).finsetCells) =
      finiteRegionCharge Q (region \ (Finset.univ : Finset T).biUnion fun t => (H t.1 t.2).finsetCells) at h
    rw [flat Y, flat H] at h
    change finiteRegionCharge Q U' = finiteRegionCharge Q U at h
    rw [h]
    simpa only [finiteRegionCharge, ← map_sum, Ideal.Quotient.eq_zero_iff_mem, hIdeal] using hZero
  have hTile : FiniteRegionTiling Q U' := by
    apply nativeFill B n Y hCount hn
    · exact fun v p => compressCutBox_nested E (hHoleCuts v p) (hCellCuts v) (hNest v p)
    · intro v p j
      change (minimum : ℤ) ≤ (compressCutBox E (H v p)).upper j - (compressCutBox E (H v p)).lower j ∧ _
      rw [compressCutBox_width_eq_of_le E (hHoleCuts v p) j (hNest v p j).2.1
        ((hBounds v p j).2.trans hOldKeep)]
      exact hBounds v p j
    · exact fun v p => A.compressCuts_holeClear E hFat' hFatKeep hCellCuts v _ (hHoleCuts v p)
        clearance hClearKeep (hClear v p)
    · intro v p q hpq
      exact compressCutBox_separated E (hHoleCuts v p) (hHoleCuts v q) (Int.natCast_nonneg _)
        (Int.ofNat_le.mpr hClearKeep) (hSep v hpq)
    · exact hCharge
  have hCube : U' ⊆ cube.finsetCells := by
    intro u hu
    obtain ⟨v, _, hv⟩ := Finset.mem_biUnion.mp (Finset.mem_sdiff.mp hu).1
    exact compressCutBox_subset_atlasCube E (A.cell v) (hCellCuts v) levelCount hLevels hv
  have hStretch : stretchRegion φ U' = U := by
    change stretchRegion φ (base \ Finset.univ.biUnion (fun v => Finset.univ.biUnion fun p =>
      (Y v p).finsetCells)) = _
    rw [← flat Y, stretchRegion_sdiff φ (fun j => (E j).mono),
      A.stretch_compressed_chart E hCellCuts]
    change region \ stretchRegion φ ((Finset.univ : Finset T).biUnion fun t =>
      (compressCutBox E (original t)).finsetCells) = _
    rw [stretch_compressed_cutFamily E Finset.univ original (fun t _ => hHoleCuts t.1 t.2)]
    rw [show ((Finset.univ : Finset T).biUnion fun t => (original t).finsetCells) =
      (Finset.univ.biUnion fun v => Finset.univ.biUnion fun p => (H v p).finsetCells) from flat H]
    try rfl
  obtain ⟨tiles, hTiles, hCover⟩ := hTile
  have hTileBound : tiles.card ≤ cube.finsetCells.card :=
    finiteTileCount_le_regionCard tiles hTiles (hCover.symm ▸ hCube)
  obtain ⟨C, hC⟩ := exists_fat_auxiliaryPrimitiveCover_of_stretch M primitiveWidth cube.finsetCells.card
    period hMP hShape hFatTiles φ (fun j => (E j).mono) (fun j => (E j).admissible) tiles hTileBound hTiles
  have hRegion : stretchRegion φ (tiles.biUnion AnchoredBox.finsetCells) = U := by rw [hCover, hStretch]
  exact ⟨C.castRegion hRegion, hC⟩

end ContinuousRectangleTilings

