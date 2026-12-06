import Theorems.RectangleTilingsCapMarkedCutAtlas
import Theorems.RectangleTilingsMarkedChartHoleFamilies
import Theorems.RectangleTilingsOuterCapEndpointArrays

/-! Prescribe the cap's array room in one actual connected chart cell. -/

set_option autoImplicit false
set_option maxHeartbeats 5000000

noncomputable section

namespace ContinuousRectangleTilings

open ProjectedArray

theorem exists_uniform_outerCapArrayChartPrimitives_four {P : Finset (Box 4)} (M : ℕ+)
    (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)) (movie : Fin 4) (primitiveWidth : ℕ) :
    ∃ minScale : ℕ, 0 < minScale ∧
    ∀ scale ≥ minScale, Nat.ModEq (M : ℕ) scale 1 →
    ∀ excludedCount chartCount arrayGap : ℕ, ∃ room fat clearance K limit : ℕ,
      0 < fat ∧ arrayGap ≤ clearance ∧
      ∀ {ι : Type} (B : HalfOpenLatticeBox 3) (I : Finset ι) (E : ι → HalfOpenLatticeBox 3),
      I.card ≤ excludedCount → (∀ p ∈ I, (E p).IsNestedIn B) →
      ((I : Set ι).PairwiseDisjoint fun p => (E p).finsetCells) →
      let core := B.finsetCells \ I.biUnion (fun p => (E p).finsetCells)
      finiteRegionCharge (deleteAxisPalette P movie) core = 0 →
      ∀ (A : ExteriorFatChart fat core) (mark : Fin A.count) (O : HalfOpenLatticeBox 3),
      A.count ≤ chartCount → O.IsNestedIn (A.cell mark) →
      (∀ j, (room : ℤ) ≤ O.upper j - O.lower j) →
      ∀ height : ℕ, ∃ k ≤ K, ∃ a : Fin k → Atom P,
        let box (p : Fin k) := arrayFootprint movie (a p) scale
        let T := Finset.univ.biUnion fun p => (box p).finsetCells
        (∀ p, (a p).height = height) ∧
        (∀ p j, O.lower j + (clearance : ℤ) ≤ (box p).lower j ∧
          (box p).upper j + (clearance : ℤ) ≤ O.upper j) ∧
        Pairwise (fun p q => (box p).SeparatedBy (box q) (clearance : ℤ)) ∧
        T ⊆ core ∧
        ∃ C : AuxiliaryBasePrimitiveCover M primitiveWidth limit (core \ T),
          ∀ p j, (primitiveWidth : ℤ) ≤ (C.box p).upper j - (C.box p).lower j := by
  classical
  obtain ⟨minScale, hMin, fill⟩ := exists_uniform_chartAuxiliaryCover M primitiveWidth
  refine ⟨minScale, hMin, ?_⟩
  intro scale hScale hPhase excludedCount chartCount arrayGap
  obtain ⟨K, chooseArrays⟩ := exists_uniform_outerCapArrays_in_room M movie hM excludedCount
  let bound := scale * (M : ℕ)
  let levelCount := 2 * (chartCount + chartCount * K)
  obtain ⟨fat, clear, limit, hFat, _, fill⟩ := fill chartCount K bound levelCount
  let clearance := max clear arrayGap
  let room := footprintPackingWidth (M : ℕ) scale clearance K
  have hClear : (clear : ℤ) ≤ clearance := Int.ofNat_le.mpr (le_max_left _ _)
  refine ⟨room, fat, clearance, K, limit, hFat, le_max_right _ _, ?_⟩
  intro ι B I E hI hE hApart core hZero A mark O hCount hO hRoom height
  have hOCore : O.finsetCells ⊆ core := hO.finsetCells_subset.trans (A.cell_subset mark)
  obtain ⟨k, hk, a, hHeight, hGap, hSep, hT, hSub, _, _, hZeroT⟩ :=
    chooseArrays B I E hI hE hApart hZero scale clearance height O hPhase hRoom hOCore
  let H (_ : Unit) (p : Fin k) := arrayFootprint movie (a p) scale
  have hMargin (p : Fin k) (j : Fin 3) :
      (A.cell mark).lower j + (clearance : ℤ) ≤ (H () p).lower j ∧
        (H () p).upper j + (clearance : ℤ) ≤ (A.cell mark).upper j :=
    arrayFootprint_margin_mono (a p) hO (hGap p) j
  have hHN (p : Fin k) : (H () p).IsNestedIn (A.cell mark) := by
    intro j
    obtain ⟨hl, hu⟩ := hMargin p j
    have hc := Int.natCast_nonneg clearance
    exact ⟨by omega, arrayFootprint_ordered movie (a p) scale j, by omega⟩
  have hHC (p : Fin k) : A.HoleClear clear mark (H () p) := by
    intro j
    obtain ⟨hl, hu⟩ := hMargin p j
    exact ⟨Or.inr (by omega), Or.inr (by omega)⟩
  have hWidth (p : Fin k) (j : Fin 3) :
      (minScale : ℤ) ≤ (H () p).upper j - (H () p).lower j ∧
      (H () p).upper j - (H () p).lower j ≤ (bound : ℤ) := by
    have hw : (deleteAxisBox movie (a p).tile.val j : ℕ) ≤ (M : ℕ) :=
      Nat.le_of_dvd M.pos (hM _ (a p).tile.property (movie.succAbove j))
    change (minScale : ℤ) ≤ (arrayFootprint movie (a p) scale).upper j -
      (arrayFootprint movie (a p) scale).lower j ∧ _
    rw [arrayFootprint_width]
    have hMul := Nat.mul_le_mul_left scale (deleteAxisBox movie (a p).tile.val j).pos
    simp only [Nat.mul_one] at hMul
    exact ⟨Int.ofNat_le.mpr (hScale.trans hMul), Int.ofNat_le.mpr (Nat.mul_le_mul_left scale hw)⟩
  obtain ⟨n, D, hn, hnested, hsize, hclear, hsep, hExact⟩ := A.install_markedHoleFamilies
    (fun _ : Unit => mark) (fun u v _ => Subsingleton.elim u v) (fun _ : Unit => k) H K minScale bound clear
    (fun _ => hk) (fun _ => hHN) (fun _ => hWidth) (fun _ => hHC)
    (fun _ _ _ h => (hSep h).lower_gap hClear)
  obtain ⟨levels, hLevels, hCells, hHoles⟩ := A.exists_markedCutAtlas n D chartCount K hCount hn
  have hResidual : finiteRegionCharge (periodPalette M)
      (core \ Finset.univ.biUnion (fun v => Finset.univ.biUnion fun p => (D v p).finsetCells)) = 0 := by
    rw [hExact]
    simpa only [Finset.univ_unique, Finset.singleton_biUnion, H] using hZeroT
  obtain ⟨C, hC⟩ := fill A n D levels hCount hn hnested hsize hclear hsep hLevels hCells hHoles hResidual
  have hRegion : core \ Finset.univ.biUnion (fun v => Finset.univ.biUnion fun p => (D v p).finsetCells) =
      core \ Finset.univ.biUnion (fun p => (arrayFootprint movie (a p) scale).finsetCells) := by
    rw [hExact]
    simp only [Finset.univ_unique, Finset.singleton_biUnion, H]
  exact ⟨k, hk, a, hHeight, hGap, hSep, hSub, C.castRegion hRegion, hC⟩

end ContinuousRectangleTilings

