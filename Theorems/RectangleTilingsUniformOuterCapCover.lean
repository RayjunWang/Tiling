import Theorems.RectangleTilingsUniformAuxiliaryCap

/-! A uniform auxiliary cover of one literal box with boundary-attached reserves. -/

set_option autoImplicit false
set_option maxHeartbeats 3300000
noncomputable section

namespace ContinuousRectangleTilings

open BoundedHoleSchedule

/-- A single outer cap box may have actual boundary contacts. Compress its
finite endpoint set, tile the bounded representative, and stretch each
whole primitive back without changing any literal physical cut. -/
theorem exists_uniform_outerCapAuxiliaryCover (M c d : ℕ+) (hcd : Nat.Coprime c d) (width : ℕ)
    (hc : width ≤ c) (hd : width ≤ d) :
    ∃ minimum : ℕ, 0 < minimum ∧ ∀ countBound oldBound : ℕ,
      ∃ fat margin bound : ℕ, 0 < fat ∧
      ∀ {ι : Type} (B : HalfOpenLatticeBox 3) (old : Finset ι) (H : ι → HalfOpenLatticeBox 3),
      old.card ≤ countBound → (∀ j, (fat : ℤ) ≤ B.upper j - B.lower j) →
      (∀ p ∈ old, (H p).IsNestedIn B) →
      (∀ p ∈ old, ∀ j, (minimum : ℤ) ≤ (H p).upper j - (H p).lower j ∧
        (H p).upper j - (H p).lower j ≤ (oldBound : ℤ)) →
      (∀ p ∈ old, ∀ j,
        ((H p).lower j = B.lower j ∨ (margin : ℤ) ≤ (H p).lower j - B.lower j) ∧
        ((H p).upper j = B.upper j ∨ (margin : ℤ) ≤ B.upper j - (H p).upper j)) →
      ((old : Set ι).Pairwise fun p q => (H p).SeparatedBy (H q) (margin : ℤ)) →
      let U := B.finsetCells \ old.biUnion (fun p => (H p).finsetCells)
      finiteRegionCharge (auxiliaryBarPalette M c d) U = 0 →
      Nonempty (AuxiliaryBasePrimitiveCover M width bound U) := by
  classical
  let Q := auxiliaryBarPalette M c d
  have hQ : TwoAxisCondition Q := auxiliaryBarPalette_twoAxisCondition M c d hcd
  obtain ⟨D, _, fill⟩ := hQ.exists_boundedPhysicalHoleFiller_three
  let factor := (M : ℕ) * (c : ℕ) * (d : ℕ)
  have hFactor : 0 < factor := Nat.mul_pos (Nat.mul_pos M.pos c.pos) d.pos
  let period : ℕ+ := ⟨factor * (D + 1), Nat.mul_pos hFactor (Nat.succ_pos _)⟩
  have hD : D ≤ (period : ℕ) := by
    have h := Nat.mul_le_mul_right (D + 1) hFactor
    simp only [Nat.one_mul] at h
    exact (Nat.le_succ D).trans h
  have hDiv : (M : ℕ) ∣ (period : ℕ) :=
    ((dvd_mul_right _ (c : ℕ)).trans (dvd_mul_right _ (d : ℕ))).trans (dvd_mul_right _ _)
  have hSides (R : Box 3) (hR : R ∈ Q) (j : Fin 3) : (R j : ℕ) ∣ (period : ℕ) :=
    (auxiliaryBar_commonPeriod M c d hR j).trans (dvd_mul_right _ _)
  obtain ⟨minimum, hMinimum, fill⟩ := fill period hSides hD
  refine ⟨minimum, hMinimum, fun countBound oldBound => ?_⟩
  obtain ⟨boundary, separation, room, fill⟩ := fill countBound oldBound
  let fat := room + 1
  let margin := max boundary separation
  let keep := fat + margin + oldBound + 1
  let limit := (compressedCohortBoundingCube period keep 1 countBound).finsetCells.card
  refine ⟨fat, margin, limit, Nat.succ_pos _, ?_⟩
  intro ι B old H hCount hFat hNested hSize hBoundary hSeparate U hCharge
  let B₁ (_ : Unit) := B
  let I₁ (_ : Unit) := old
  let H₁ (_ : Unit) := H
  have hKeep : 0 < keep := Nat.succ_pos _
  let C (j : Fin 3) := Classical.choice (exists_finiteCutCompression (cohortChartCuts B₁ I₁ H₁ j) period keep hKeep)
  let A := compressCutBox C B
  let F (p : ι) := compressCutBox C (H p)
  have hBcut : UsesCuts (cohortChartCuts B₁ I₁ H₁) B := cohortChartCuts_box B₁ I₁ H₁ ()
  have hHcut (p : ι) (hp : p ∈ old) : UsesCuts (cohortChartCuts B₁ I₁ H₁) (H p) :=
    cohortChartCuts_hole B₁ I₁ H₁ () hp
  have hB' (j : Fin 3) : (fat : ℤ) ≤ A.upper j - A.lower j :=
    compressCutBox_width_ge C hBcut fat (Int.natCast_nonneg _) (by dsimp only [keep]; omega) j (hFat j)
  have hHN (p : ι) (hp : p ∈ old) : (F p).IsNestedIn A := compressCutBox_nested C (hHcut p hp) hBcut (hNested p hp)
  have hF' (p : ι) (hp : p ∈ old) (j : Fin 3) : (minimum : ℤ) ≤ (F p).upper j - (F p).lower j ∧
      (F p).upper j - (F p).lower j ≤ (oldBound : ℤ) := by
    change (minimum : ℤ) ≤ (compressCutBox C (H p)).upper j - (compressCutBox C (H p)).lower j ∧ _
    rw [compressCutBox_width_eq_of_le C (hHcut p hp) j (hNested p hp j).2.1
      ((hSize p hp j).2.trans (by dsimp only [keep]; omega))]
    exact hSize p hp j
  have hApart : (old : Set ι).Pairwise fun p q => (F p).SeparatedBy (F q) (margin : ℤ) :=
    fun p hp q hq h => compressCutBox_separated C (hHcut p hp) (hHcut q hq) (Int.natCast_nonneg _)
      (by dsimp only [keep]; omega) (hSeparate hp hq h)
  have hL (p : ι) (hp : p ∈ old) (j : Fin 3) :
      (F p).lower j = A.lower j ∨ (boundary : ℤ) ≤ (F p).lower j - A.lower j := by
    rcases (hBoundary p hp j).1 with he | hb
    · left
      exact congrArg (C j).compressed he
    · right
      have hl := ((C j).distances _ (hBcut j).1 _ (hHcut p hp j).1 (hNested p hp j).1).1
      have hM : boundary ≤ margin := le_max_left _ _
      change _ ≤ (C j).compressed ((H p).lower j) - (C j).compressed (B.lower j)
      dsimp only [keep] at hl
      omega
  have hU (p : ι) (hp : p ∈ old) (j : Fin 3) :
      (F p).upper j = A.upper j ∨ (boundary : ℤ) ≤ A.upper j - (F p).upper j := by
    rcases (hBoundary p hp j).2 with he | hb
    · left
      exact congrArg (C j).compressed he
    · right
      have hu := ((C j).distances _ (hHcut p hp j).2 _ (hBcut j).2 (hNested p hp j).2.2).1
      have hM : boundary ≤ margin := le_max_left _ _
      change _ ≤ (C j).compressed (B.upper j) - (C j).compressed ((H p).upper j)
      dsimp only [keep] at hu
      omega
  have hOrd (j : Fin 3) : B.lower j ≤ B.upper j :=
    sub_nonneg.mp ((Int.natCast_nonneg _).trans (hFat j))
  have hOrdA : A.lower 0 ≤ A.upper 0 := sub_nonneg.mp ((Int.natCast_nonneg _).trans (hB' 0))
  have hGeom : Geometry minimum oldBound boundary (separation : ℤ) (A.lower 0) (depth A)
      (footprint A) old F :=
    geometry_of_ambient A hOrdA minimum oldBound boundary separation old F hHN
      (fun p hp j => (hF' p hp j).1) (fun p hp j => (hF' p hp j).2) hL hU
      (fun _ hp _ hq hn => (hApart hp hq hn).lower_gap (Int.ofNat_le.mpr (le_max_right _ _)))
  have hA' : tailPrismCells (A.lower 0) (depth A) (footprint A).finsetCells = A.finsetCells := by
    rw [tailPrismCells_box, prism_eq A hOrdA]
  have hRegion : finiteRegionCharge Q (A.finsetCells \ old.biUnion (fun p => (F p).finsetCells)) =
      finiteRegionCharge Q U :=
    region_charge_compress_eq B₁ I₁ H₁ C hQ hSides (fun _ => hOrd) (fun _ => hNested)
      (fun _ _ hp _ hq hh => (hSeparate hp hq hh).disjoint_finsetCells (Int.natCast_nonneg _))
      (fun _ _ hp _ hq hh => (hApart hp hq hh).disjoint_finsetCells (Int.natCast_nonneg _)) ()
  have hWidth (j : Fin 2) : (room : ℤ) ≤ (footprint A).upper j - (footprint A).lower j :=
    (Int.ofNat_le.mpr (Nat.le_succ room)).trans (hB' j.succ)
  have hHeight : room ≤ depth A := Int.ofNat_le.mp (by
    rw [depth_cast A hOrdA]
    exact (Int.ofNat_le.mpr (Nat.le_succ room)).trans (hB' 0))
  have hFill := fill (footprint A) old F (A.lower 0) (depth A) hWidth hHeight hCount hGeom
    (by rw [hA', hRegion]; exact hCharge)
  rw [hA'] at hFill
  obtain ⟨tiles, hTiles, hCover⟩ := hFill
  have hBounding : (A.finsetCells \ old.biUnion (fun p => (F p).finsetCells)) ⊆
      (compressedCohortBoundingCube period keep 1 countBound).finsetCells := by
    simpa [cohortPuncturedCells, B₁, I₁, H₁, A, F] using
      compressed_puncturedCells_subset_cube B₁ I₁ H₁ C (N := 1) (by simp) (fun _ => hCount)
  have hMax : tiles.card ≤ limit := finiteTileCount_le_regionCard tiles hTiles (hCover.symm ▸ hBounding)
  let φ := fun j => (C j).stretch
  let cover := AuxiliaryBasePrimitiveCover.stretchAuxiliaryTiles M c d width limit period hc hd hDiv φ
    (fun j => (C j).mono) (fun j => (C j).admissible) tiles hMax hTiles
  have hRebuild : stretchRegion φ (tiles.biUnion AnchoredBox.finsetCells) = U := by
    rw [hCover]
    simpa [cohortPuncturedCells, B₁, I₁, H₁, A, F, U] using stretch_compressed_puncturedCells B₁ I₁ H₁ C
  exact ⟨cover.castRegion hRebuild⟩

end ContinuousRectangleTilings
