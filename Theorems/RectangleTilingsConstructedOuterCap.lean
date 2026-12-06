import Theorems.RectangleTilingsUniformOuterCapCover
import Theorems.RectangleTilingsOuterCapArrays
import Theorems.RectangleTilingsReflectedOuterCap

/-! Choose and positively compile the actual outer cap with literal reserves. -/

set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section

namespace ContinuousRectangleTilings

open ProjectedArray

def ConstructedOuterCapAtScale (P : Finset (Box 4)) (M : ℕ+) (movie : Fin 4)
    (minimum capHeight scale : ℕ) : Prop :=
      ∀ countBound oldBound : ℕ,
      ∃ margin room arrayBound channelBound : ℕ,
      ∀ {ι : Type} (B : HalfOpenLatticeBox 3) (I : Finset ι) (H : ι → HalfOpenLatticeBox 3),
      I.card ≤ countBound → (∀ j, (room : ℤ) ≤ B.upper j - B.lower j) →
      (∀ p ∈ I, (H p).IsNestedIn B) →
      (∀ p ∈ I, ∀ j, (minimum : ℤ) ≤ (H p).upper j - (H p).lower j ∧
        (H p).upper j - (H p).lower j ≤ (oldBound : ℤ)) →
      (∀ p ∈ I, ∀ j,
        ((H p).lower j = B.lower j ∨ (margin : ℤ) ≤ (H p).lower j - B.lower j) ∧
        ((H p).upper j = B.upper j ∨ (margin : ℤ) ≤ B.upper j - (H p).upper j)) →
      ((I : Set ι).Pairwise fun p q => (H p).SeparatedBy (H q) (margin : ℤ)) →
      let V := B.finsetCells \ I.biUnion (fun p => (H p).finsetCells)
      finiteRegionCharge (ContinuousRectangleTilings.deleteAxisPalette P movie) V = 0 →
      ∀ (start : ℤ) (height : ℕ), capHeight ≤ height →
      ∃ (k r : ℕ) (a : Fin k → Atom P) (ports : Fin r → HalfOpenLatticeBox 4),
        let full := extrudedRegion movie start height V
        let incoming := arrayInputPrefix Finset.univ movie scale start a
        let excluded := Finset.univ.biUnion (fun p => (ports p).finsetCells)
        k ≤ arrayBound ∧ r ≤ channelBound ∧ (∀ p, (a p).height = height) ∧
        Pairwise (fun p q => Disjoint (arrayFootprint movie (a p) scale).finsetCells
          (arrayFootprint movie (a q) scale).finsetCells) ∧
        (∀ p, (ports p).lower movie = start ∧ ∃ j, j ≠ movie ∧
          ((M : ℕ) : ℤ) ∣ (ports p).upper j - (ports p).lower j) ∧
        (∀ p j, (ports p).lower j < (ports p).upper j) ∧
        Pairwise (fun p q => Disjoint (ports p).finsetCells (ports q).finsetCells) ∧
        Disjoint incoming excluded ∧ incoming ∪ excluded ⊆ full ∧
        FiniteRegionTiling P (full \ (incoming ∪ excluded))

/-- Choose the array inventory and compile the literal inward cap at
any sufficiently large scale of residue one. -/
theorem TwoAxisCondition.exists_constructedOuterCapAtScale_four {P : Finset (Box 4)}
    (hP : TwoAxisCondition P) (M : ℕ+) (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)) (movie : Fin 4) :
    ∃ minimum capHeight : ℕ, 0 < minimum ∧ 0 < capHeight ∧
      ∀ scale ≥ minimum, Nat.ModEq (M : ℕ) scale 1 → ConstructedOuterCapAtScale P M movie minimum capHeight scale := by
  classical
  obtain ⟨capHeight, hCapHeight, compile⟩ := hP.exists_reflectedAuxiliaryFinalCap_four M hM
  obtain ⟨c, d, _, hcd, _, _, hc, hd, _, _, _⟩ := exists_auxiliaryBarScales M capHeight
  obtain ⟨minimum, hMin, buildCover⟩ := exists_uniform_outerCapAuxiliaryCover M c d hcd capHeight hc hd
  refine ⟨minimum, capHeight, hMin, hCapHeight, ?_⟩
  intro scale hScale hPhase countBound oldBound
  obtain ⟨arrayBound, chooseArrays⟩ := exists_uniform_outerCapArrays M movie hM countBound
  let holeBound := max oldBound (scale * (M : ℕ))
  obtain ⟨fat, margin, channelBound, _, buildCover⟩ := buildCover (countBound + arrayBound) holeBound
  let side := footprintPackingWidth (M : ℕ) scale margin arrayBound
  let room := fat + ((countBound + 1) * (side + oldBound + 2 * margin) + 2 * margin)
  refine ⟨margin, room, arrayBound, channelBound, ?_⟩
  intro ι B I H hCount hRoom hNested hWidths hBoundary hSep V hCharge start height hHeight
  have hDisj : (I : Set ι).PairwiseDisjoint (fun p => (H p).finsetCells) :=
    fun _ hp _ hq hn => (hSep hp hq hn).disjoint_finsetCells (Int.natCast_nonneg _)
  have hRoomArray (j : Fin 3) : (( (countBound + 1) * (side + oldBound + 2 * margin) + 2 * margin : ℕ) : ℤ) ≤
      B.upper j - B.lower j :=
    (Int.ofNat_le.mpr (Nat.le_add_left _ _)).trans (hRoom j)
  obtain ⟨k, hK, a, hType, hClear, hPair, hArrayAvoid, hIn, _, _, hAuxCharge⟩ :=
    chooseArrays B I H hCount hNested hDisj hCharge scale oldBound margin margin height hPhase
      (fun p hp => ⟨0, (hWidths p hp 0).2⟩) hRoomArray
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
      | inr q => exact hPair p q (fun h => hn (congrArg Sum.inr h))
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
  have hOldCharge : finiteRegionCharge (auxiliaryBarPalette M c d)
      (B.finsetCells \ old.biUnion (fun p => (boxes p).finsetCells)) = 0 := by
    rw [hExact]
    change finiteRegionCharge (periodPalette M) (V \ T) = 0 at hAuxCharge
    exact (auxiliaryBarPalette_zeroCharge_iff M c d hcd (V \ T)).mpr hAuxCharge
  obtain ⟨cover⟩ := buildCover B old boxes hCountOld
    (fun j => (Int.ofNat_le.mpr (Nat.le_add_right _ _)).trans (hRoom j))
    hOldNested hOldWidths hOldBoundary hOldSep hOldCharge
  let cover' := cover.castRegion hExact
  obtain ⟨ports, hPorts, hPD, hSub, hDis, hTile⟩ :=
    compile Finset.univ a movie scale V start height channelBound hHeight (fun p _ => hType p) hIn cover'
  refine ⟨k, cover'.count, a, ports, hK, cover'.count_le, hType,
    (fun p q hne => (hPair p q hne).disjoint_finsetCells (Int.natCast_nonneg _)), ?_, ?_, hPD, hDis, hSub, hTile⟩
  · intro p
    exact ⟨(hPorts p).2.2.1, movie.succAbove (cover'.normal p), Fin.succAbove_ne _ _, (hPorts p).2.2.2.1⟩
  · intro p j
    by_cases h : j = movie.succAbove (cover'.normal p)
    · subst j
      rw [(hPorts p).1, (hPorts p).2.1]
      exact (cover'.geometry p).supportPositive
    · exact sub_pos.mp ((hPorts p).2.2.2.2 j h).1

theorem exists_phaseOneScale_ge (M : ℕ+) (minimum : ℕ) :
    ∃ scale ≥ minimum, 0 < scale ∧ Nat.ModEq (M : ℕ) scale 1 := by
  let scale := (minimum + 1) * (M : ℕ) + 1
  have hh := Nat.mul_le_mul_left (minimum + 1) M.pos
  simp only [Nat.mul_one] at hh
  refine ⟨scale, by dsimp only [scale]; omega, by dsimp only [scale]; omega, ?_⟩
  show scale % (M : ℕ) = 1 % (M : ℕ)
  simp [scale, Nat.add_mod]

theorem TwoAxisCondition.exists_constructedOuterCap_four {P : Finset (Box 4)}
    (hP : TwoAxisCondition P) (M : ℕ+) (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)) (movie : Fin 4) :
    ∃ minimum capHeight scale : ℕ, 0 < minimum ∧ 0 < capHeight ∧ minimum ≤ scale ∧
      Nat.ModEq (M : ℕ) scale 1 ∧ ConstructedOuterCapAtScale P M movie minimum capHeight scale := by
  obtain ⟨minimum, capHeight, hMin, hHeight, cap⟩ := hP.exists_constructedOuterCapAtScale_four M hM movie
  obtain ⟨scale, hScale, _, hPhase⟩ := exists_phaseOneScale_ge M minimum
  exact ⟨minimum, capHeight, scale, hMin, hHeight, hScale, hPhase, cap scale hScale hPhase⟩

end ContinuousRectangleTilings
