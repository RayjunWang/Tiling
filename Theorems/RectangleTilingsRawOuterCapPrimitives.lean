import Theorems.RectangleTilingsConstructedOuterCap
import Theorems.RectangleTilingsFatOuterCapPalette
import Theorems.RectangleTilingsOuterCapGridEndpointArrays

/-! Prepare the actual outer-cap arrays and its auxiliary primitives before choosing outlets. -/

set_option autoImplicit false
set_option maxHeartbeats 2400000
noncomputable section

namespace ContinuousRectangleTilings

open ProjectedArray

/-- The physical columns are kept in their entire actual footprints.
Choose the cap array anchors with prescribed additional room and expose
the whole auxiliary upper decomposition for joint window selection. -/
theorem exists_rawOuterCapPrimitives_in_cell_four {P : Finset (Box 4)}
    (M : ℕ+) (hM : ∀ R ∈ P, ∀ k, (R k : ℕ) ∣ (M : ℕ)) (movie : Fin 4) (primitiveWidth : ℕ) :
    ∃ minimum : ℕ, 0 < minimum ∧
    ∀ scale ≥ minimum, Nat.ModEq (M : ℕ) scale 1 →
    ∀ countBound oldBound arrayGap : ℕ, ∃ margin room slotWidth arrayBound channelBound : ℕ,
      arrayGap ≤ margin ∧
      ∀ {ι : Type} (B cell : HalfOpenLatticeBox 3) (I : Finset ι) (H : ι → HalfOpenLatticeBox 3),
      cell.IsNestedIn B → (∀ j, (slotWidth : ℤ) ≤ cell.upper j - cell.lower j) →
      I.card ≤ countBound → (∀ j, (room : ℤ) ≤ B.upper j - B.lower j) →
      (∀ p ∈ I, (H p).IsNestedIn B) →
      (∀ p ∈ I, ∀ j, (minimum : ℤ) ≤ (H p).upper j - (H p).lower j ∧
        (H p).upper j - (H p).lower j ≤ (oldBound : ℤ)) →
      (∀ p ∈ I, ∀ j,
        ((H p).lower j = B.lower j ∨ (margin : ℤ) ≤ (H p).lower j - B.lower j) ∧
        ((H p).upper j = B.upper j ∨ (margin : ℤ) ≤ B.upper j - (H p).upper j)) →
      ((I : Set ι).Pairwise fun p q => (H p).SeparatedBy (H q) (margin : ℤ)) →
      let V := B.finsetCells \ I.biUnion (fun p => (H p).finsetCells)
      finiteRegionCharge (deleteAxisPalette P movie) V = 0 →
      ∀ height : ℕ, ∃ k ≤ arrayBound, ∃ a : Fin k → Atom P,
        let A (p : Fin k) := arrayFootprint movie (a p) scale
        let T := Finset.univ.biUnion fun p => (A p).finsetCells
        (∀ p, (a p).height = height) ∧
        (∀ p j, cell.lower j + (margin : ℤ) ≤ (A p).lower j ∧
          (A p).upper j + (margin : ℤ) ≤ cell.upper j) ∧
        (∀ p j, B.lower j + (margin : ℤ) ≤ (A p).lower j ∧
          (A p).upper j + (margin : ℤ) ≤ B.upper j) ∧
        Pairwise (fun p q => (A p).SeparatedBy (A q) (margin : ℤ)) ∧
        (∀ p q, q ∈ I → (A p).SeparatedBy (H q) (margin : ℤ)) ∧
        T ⊆ V ∧
        ∃ cover : AuxiliaryBasePrimitiveCover M primitiveWidth channelBound (V \ T),
          ∀ p j, (primitiveWidth : ℤ) ≤ (cover.box p).upper j - (cover.box p).lower j := by
  classical
  obtain ⟨Q, period, hQ, hMP, hDiv, hShape, hFat, hIdeal⟩ := exists_fatOuterCapPalette M primitiveWidth
  obtain ⟨minimum, hMin, buildCover⟩ :=
    exists_uniform_outerCapFatAuxiliaryCover hQ M period primitiveWidth hMP hDiv hShape hFat
  have hNeutral (U : Finset (Site 3)) :
      finiteRegionCharge Q U = 0 ↔ finiteRegionCharge (periodPalette M) U = 0 := by
    simp only [finiteRegionCharge, ← map_sum, Ideal.Quotient.eq_zero_iff_mem, hIdeal]
  refine ⟨minimum, hMin, ?_⟩
  intro scale hScale hPhase countBound oldBound arrayGap
  obtain ⟨arrayBound, chooseArrays⟩ := exists_uniform_outerCapArrays_in_endpoint_cell M movie hM countBound
  let holeBound := max oldBound (scale * (M : ℕ))
  obtain ⟨fat, nativeMargin, channelBound, _, buildCover⟩ := buildCover (countBound + arrayBound) holeBound
  let margin := max arrayGap nativeMargin
  let side := footprintPackingWidth (M : ℕ) scale margin arrayBound
  let room := fat
  let slotWidth := (countBound + 1) * (side + oldBound)
  refine ⟨margin, room, slotWidth, arrayBound, channelBound, le_max_left _ _, ?_⟩
  intro ι B cell I H hCell hCellWidth hCount hRoom hNested hWidths hBoundary hSep V hCharge height
  have hDisj : (I : Set ι).PairwiseDisjoint (fun p => (H p).finsetCells) :=
    fun _ hp _ hq hn => (hSep hp hq hn).disjoint_finsetCells (Int.natCast_nonneg _)
  obtain ⟨k, hK, a, hType, hCellClear, hClear, hPair, hArrayAvoid, _, hIn, _, _, hAuxCharge⟩ :=
    chooseArrays B I H hCount hNested hDisj hCharge scale oldBound margin height cell hPhase
      hCell (fun p hp => ⟨0, (hWidths p hp 0).2⟩) hCellWidth
  let A (p : Fin k) := arrayFootprint movie (a p) scale
  let T := Finset.univ.biUnion fun p => (A p).finsetCells
  let old := I.disjSum (Finset.univ : Finset (Fin k))
  let boxes : ι ⊕ Fin k → HalfOpenLatticeBox 3 := Sum.elim H A
  have hCountOld : old.card ≤ countBound + arrayBound := by
    simp only [old, Finset.card_disjSum, Finset.card_univ, Fintype.card_fin]
    omega
  have hANested (p : Fin k) : (A p).IsNestedIn B := by
    intro j
    obtain ⟨hl, hu⟩ := hClear p j
    change B.lower j + (margin : ℤ) ≤ (A p).lower j at hl
    change (A p).upper j + (margin : ℤ) ≤ B.upper j at hu
    exact ⟨by omega, arrayFootprint_ordered movie (a p) scale j, by omega⟩
  have hOldNested (p : ι ⊕ Fin k) (hp : p ∈ old) : (boxes p).IsNestedIn B := by
    cases p with
    | inl p => exact hNested p (Finset.inl_mem_disjSum.mp hp)
    | inr p => exact hANested p
  have hOldWidths (p : ι ⊕ Fin k) (hp : p ∈ old) (j : Fin 3) :
      (minimum : ℤ) ≤ (boxes p).upper j - (boxes p).lower j ∧
      (boxes p).upper j - (boxes p).lower j ≤ (holeBound : ℤ) := by
    cases p with
    | inl p =>
      obtain ⟨hl, hu⟩ := hWidths p (Finset.inl_mem_disjSum.mp hp) j
      exact ⟨hl, hu.trans (Int.ofNat_le.mpr (le_max_left _ _))⟩
    | inr p =>
      have hSide : (deleteAxisBox movie (a p).tile.val j : ℕ) ≤ (M : ℕ) :=
        Nat.le_of_dvd M.pos (hM _ (a p).tile.property (movie.succAbove j))
      have hLo : minimum ≤ scale * (deleteAxisBox movie (a p).tile.val j : ℕ) := hScale.trans
        (by simpa using Nat.mul_le_mul_left scale (deleteAxisBox movie (a p).tile.val j).pos)
      have hHi : scale * (deleteAxisBox movie (a p).tile.val j : ℕ) ≤ holeBound :=
        (Nat.mul_le_mul_left scale hSide).trans (le_max_right oldBound (scale * (M : ℕ)))
      change (minimum : ℤ) ≤ (A p).upper j - (A p).lower j ∧ (A p).upper j - (A p).lower j ≤ (holeBound : ℤ)
      rw [arrayFootprint_width]
      exact ⟨Int.ofNat_le.mpr hLo, Int.ofNat_le.mpr hHi⟩
  have hOldBoundary (p : ι ⊕ Fin k) (hp : p ∈ old) (j : Fin 3) :
      ((boxes p).lower j = B.lower j ∨ (margin : ℤ) ≤ (boxes p).lower j - B.lower j) ∧
      ((boxes p).upper j = B.upper j ∨ (margin : ℤ) ≤ B.upper j - (boxes p).upper j) := by
    cases p with
    | inl p => exact hBoundary p (Finset.inl_mem_disjSum.mp hp) j
    | inr p =>
      obtain ⟨hl, hu⟩ := hClear p j
      change B.lower j + (margin : ℤ) ≤ (A p).lower j at hl
      change (A p).upper j + (margin : ℤ) ≤ B.upper j at hu
      exact ⟨Or.inr (by change _ ≤ (A p).lower j - _; omega), Or.inr (by change _ ≤ _ - (A p).upper j; omega)⟩
  have hOldSep : (old : Set (ι ⊕ Fin k)).Pairwise fun p q => (boxes p).SeparatedBy (boxes q) (margin : ℤ) := by
    intro p hp q hq hn
    cases p with
    | inl p =>
      cases q with
      | inl q => exact hSep (Finset.inl_mem_disjSum.mp hp) (Finset.inl_mem_disjSum.mp hq) (fun h => hn (congrArg Sum.inl h))
      | inr q =>
        obtain ⟨j, hj⟩ := hArrayAvoid q p (Finset.inl_mem_disjSum.mp hp)
        exact ⟨j, hj.symm⟩
    | inr p =>
      cases q with
      | inl q => exact hArrayAvoid p q (Finset.inl_mem_disjSum.mp hq)
      | inr q => exact hPair (fun h => hn (congrArg Sum.inr h))
  have hOldCells : old.biUnion (fun p => (boxes p).finsetCells) =
      (I.biUnion fun p => (H p).finsetCells) ∪ T := by
    ext u
    simp only [Finset.mem_biUnion, Finset.mem_union, old, boxes, T]
    constructor
    · rintro ⟨p, hp, h⟩
      cases p with
      | inl p => exact Or.inl ⟨p, Finset.inl_mem_disjSum.mp hp, h⟩
      | inr p => exact Or.inr ⟨p, Finset.inr_mem_disjSum.mp hp, h⟩
    · rintro (⟨p, hp, h⟩ | ⟨p, hp, h⟩)
      · exact ⟨Sum.inl p, Finset.inl_mem_disjSum.mpr hp, h⟩
      · exact ⟨Sum.inr p, Finset.inr_mem_disjSum.mpr hp, h⟩
  have hExact : B.finsetCells \ old.biUnion (fun p => (boxes p).finsetCells) = V \ T := by
    rw [hOldCells]
    exact (sdiff_sdiff B.finsetCells (I.biUnion fun p => (H p).finsetCells) T).symm
  have hOldCharge : finiteRegionCharge Q
      (B.finsetCells \ old.biUnion (fun p => (boxes p).finsetCells)) = 0 := by
    rw [hExact]
    change finiteRegionCharge (periodPalette M) (V \ T) = 0 at hAuxCharge
    exact (hNeutral (V \ T)).mpr hAuxCharge
  have hMar : (nativeMargin : ℤ) ≤ margin := Int.ofNat_le.mpr (le_max_right _ _)
  have hOldBoundary' (p : ι ⊕ Fin k) (hp : p ∈ old) (j : Fin 3) :
      ((boxes p).lower j = B.lower j ∨ (nativeMargin : ℤ) ≤ (boxes p).lower j - B.lower j) ∧
      ((boxes p).upper j = B.upper j ∨ (nativeMargin : ℤ) ≤ B.upper j - (boxes p).upper j) := by
    obtain ⟨hl, hu⟩ := hOldBoundary p hp j
    exact ⟨hl.imp_right (fun h => hMar.trans h), hu.imp_right (fun h => hMar.trans h)⟩
  have hOldSep' : (old : Set (ι ⊕ Fin k)).Pairwise
      (fun p q => (boxes p).SeparatedBy (boxes q) (nativeMargin : ℤ)) := by
    intro p hp q hq hne
    obtain ⟨j, hj⟩ := hOldSep hp hq hne
    exact ⟨j, hj.imp (fun h => by omega) (fun h => by omega)⟩
  obtain ⟨cover, hAllWidths⟩ := buildCover B old boxes hCountOld
    hRoom
    hOldNested hOldWidths hOldBoundary' hOldSep' hOldCharge
  exact ⟨k, hK, a, hType, hCellClear, hClear, hPair, hArrayAvoid, hIn,
    cover.castRegion hExact, hAllWidths⟩

end ContinuousRectangleTilings
