import Theorems.RectangleTilingsTerminalEscapeChart

/-!
# A disjoint common comb for actual long private columns

The common spine avoids every private footprint in its y coordinate.
Each straight branch excludes both the footprint and the spine band.
Thus the whole spine is retained as one box, with no cut through a room.
-/

set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section

namespace ContinuousRectangleTilings.PrivateColumnComb

open SparseDetours TerminalEscapes TerminalEscapePartition

def stem (a : ℕ) (q : Site 2) (spineY : ℤ) : HalfOpenLatticeBox 2 :=
  if q 1 + a ≤ spineY then rectangle (q 0) (q 0 + a) (q 1 + a) spineY
    else rectangle (q 0) (q 0 + a) (spineY + a) (q 1)

def spine (a : ℕ) (left right spineY : ℤ) : HalfOpenLatticeBox 2 :=
  rectangle left right spineY (spineY + a)

abbrev Index (κ : Type) := κ ⊕ (κ ⊕ Unit)

theorem index_card {κ : Type} [Fintype κ] : Fintype.card (Index κ) = 2 * Fintype.card κ + 1 := by
  simp only [Index, Fintype.card_sum, Fintype.card_unit]
  omega

def cell {κ : Type} (a : ℕ) (q : κ → Site 2) (start : κ → ℤ) (height : κ → ℕ)
    (level : ℤ) (length : ℕ) (left right spineY : ℤ) : Index κ → HalfOpenLatticeBox 3 :=
  Sum.elim (fun i => tailPrismBox (start i) (height i) (square a (q i)))
    (Sum.elim (fun i => tailPrismBox level length (stem a (q i) spineY))
      (fun _ => tailPrismBox level length (spine a left right spineY)))

theorem tail_disjoint (A B : HalfOpenLatticeBox 2) (h : Disjoint A.finsetCells B.finsetCells)
    (s t : ℤ) (hA hB : ℕ) :
    Disjoint (tailPrismBox s hA A).finsetCells (tailPrismBox t hB B).finsetCells := by
  apply Finset.disjoint_left.mpr
  intro u hu hv
  rw [← tailPrismCells_box] at hu hv
  exact Finset.disjoint_left.mp h ((mem_tailPrismCells _ _ _ u).mp hu).2.2
    ((mem_tailPrismCells _ _ _ u).mp hv).2.2

theorem square_square_disjoint (a : ℕ) (p q : Site 2)
    (h : p 0 + (a : ℤ) ≤ q 0 ∨ q 0 + (a : ℤ) ≤ p 0) :
    Disjoint (square a p).finsetCells (square a q).finsetCells := by
  apply Finset.disjoint_left.mpr
  intro u hu hv
  have hp := (((square a p).mem_finsetCells_iff u).mp hu) 0
  have hq := (((square a q).mem_finsetCells_iff u).mp hv) 0
  change p 0 ≤ u 0 ∧ u 0 < p 0 + (a : ℤ) at hp
  change q 0 ≤ u 0 ∧ u 0 < q 0 + (a : ℤ) at hq
  rcases h with h | h <;> omega

theorem stem_xbounds (a : ℕ) (q : Site 2) (s : ℤ) (u : Site 2)
    (hu : u ∈ (stem a q s).finsetCells) : q 0 ≤ u 0 ∧ u 0 < q 0 + a := by
  have hh := (((stem a q s).mem_finsetCells_iff u).mp hu) 0
  by_cases h : q 1 + a ≤ s <;> simpa only [stem, h, if_true, if_false, rectangle, Matrix.cons_val_zero] using hh

theorem square_stem_disjoint (a : ℕ) (p q : Site 2) (s : ℤ)
    (h : p 0 + (a : ℤ) ≤ q 0 ∨ q 0 + (a : ℤ) ≤ p 0) :
    Disjoint (square a p).finsetCells (stem a q s).finsetCells := by
  apply Finset.disjoint_left.mpr
  intro u hu hv
  have hp := (((square a p).mem_finsetCells_iff u).mp hu) 0
  have hq := stem_xbounds a q s u hv
  change p 0 ≤ u 0 ∧ u 0 < p 0 + (a : ℤ) at hp
  rcases h with h | h <;> omega

theorem square_own_stem_disjoint (a : ℕ) (q : Site 2) (s : ℤ) :
    Disjoint (square a q).finsetCells (stem a q s).finsetCells := by
  apply Finset.disjoint_left.mpr
  intro u hu hv
  have hp := (((square a q).mem_finsetCells_iff u).mp hu) 1
  have hq := (((stem a q s).mem_finsetCells_iff u).mp hv) 1
  change q 1 ≤ u 1 ∧ u 1 < q 1 + (a : ℤ) at hp
  by_cases h : q 1 + a ≤ s
  · simp only [stem, if_pos h, rectangle, Matrix.cons_val_one, Matrix.cons_val_zero] at hq
    omega
  · simp only [stem, if_neg h, rectangle, Matrix.cons_val_one, Matrix.cons_val_zero] at hq
    omega

theorem stem_stem_disjoint (a : ℕ) (p q : Site 2) (s : ℤ)
    (h : p 0 + (a : ℤ) ≤ q 0 ∨ q 0 + (a : ℤ) ≤ p 0) :
    Disjoint (stem a p s).finsetCells (stem a q s).finsetCells := by
  apply Finset.disjoint_left.mpr
  intro u hu hv
  have hp := stem_xbounds a p s u hu
  have hq := stem_xbounds a q s u hv
  rcases h with h | h <;> omega

theorem square_spine_disjoint (a : ℕ) (q : Site 2) (left right s : ℤ)
    (h : q 1 + (a : ℤ) ≤ s ∨ s + (a : ℤ) ≤ q 1) :
    Disjoint (square a q).finsetCells (spine a left right s).finsetCells := by
  apply Finset.disjoint_left.mpr
  intro u hu hv
  have hp := (((square a q).mem_finsetCells_iff u).mp hu) 1
  have hq := (((spine a left right s).mem_finsetCells_iff u).mp hv) 1
  change q 1 ≤ u 1 ∧ u 1 < q 1 + (a : ℤ) at hp
  change s ≤ u 1 ∧ u 1 < s + (a : ℤ) at hq
  rcases h with h | h <;> omega

theorem stem_spine_disjoint (a : ℕ) (q : Site 2) (left right s : ℤ) :
    Disjoint (stem a q s).finsetCells (spine a left right s).finsetCells := by
  apply Finset.disjoint_left.mpr
  intro u hu hv
  have hp := (((stem a q s).mem_finsetCells_iff u).mp hu) 1
  have hq := (((spine a left right s).mem_finsetCells_iff u).mp hv) 1
  change s ≤ u 1 ∧ u 1 < s + (a : ℤ) at hq
  by_cases h : q 1 + a ≤ s
  · simp only [stem, if_pos h, rectangle, Matrix.cons_val_one, Matrix.cons_val_zero] at hp
    omega
  · simp only [stem, if_neg h, rectangle, Matrix.cons_val_one, Matrix.cons_val_zero] at hp
    omega

theorem cells_disjoint {κ : Type} (a : ℕ) (q : κ → Site 2) (start : κ → ℤ) (height : κ → ℕ)
    (level : ℤ) (length : ℕ) (left right s : ℤ)
    (hX : Pairwise fun i j => q i 0 + (a : ℤ) ≤ q j 0 ∨ q j 0 + (a : ℤ) ≤ q i 0)
    (hY : ∀ i, q i 1 + (a : ℤ) ≤ s ∨ s + (a : ℤ) ≤ q i 1) :
    Pairwise fun i j => Disjoint (cell a q start height level length left right s i).finsetCells
      (cell a q start height level length left right s j).finsetCells := by
  intro i j hij
  cases i with
  | inl i =>
    cases j with
    | inl j => exact tail_disjoint _ _ (square_square_disjoint a _ _ (hX (fun h => hij (congrArg Sum.inl h)))) _ _ _ _
    | inr j =>
      cases j with
      | inl j =>
        by_cases he : i = j
        · subst j
          exact tail_disjoint _ _ (square_own_stem_disjoint a _ s) _ _ _ _
        · exact tail_disjoint _ _ (square_stem_disjoint a _ _ s (hX he)) _ _ _ _
      | inr j => exact tail_disjoint _ _ (square_spine_disjoint a _ left right s (hY i)) _ _ _ _
  | inr i =>
    cases j with
    | inl j =>
      cases i with
      | inl i =>
        by_cases he : i = j
        · subst j
          exact (tail_disjoint _ _ (square_own_stem_disjoint a _ s) _ _ _ _).symm
        · exact (tail_disjoint _ _ (square_stem_disjoint a _ _ s (hX (Ne.symm he))) _ _ _ _).symm
      | inr i => exact (tail_disjoint _ _ (square_spine_disjoint a _ left right s (hY j)) _ _ _ _).symm
    | inr j =>
      cases i with
      | inl i =>
        cases j with
        | inl j => exact tail_disjoint _ _ (stem_stem_disjoint a _ _ s (hX (fun h => hij (congrArg (fun x => Sum.inr (Sum.inl x)) h)))) _ _ _ _
        | inr j => exact tail_disjoint _ _ (stem_spine_disjoint a _ left right s) _ _ _ _
      | inr i =>
        cases j with
        | inl j => exact (tail_disjoint _ _ (stem_spine_disjoint a _ left right s) _ _ _ _).symm
        | inr j => exact (hij (by cases i; cases j; rfl)).elim

theorem tail_fat_y (a : ℕ) (A B : HalfOpenLatticeBox 2) (s t : ℤ) (hA hB : ℕ)
    (hFace : A.upper 1 = B.lower 1 ∨ B.upper 1 = A.lower 1)
    (hX : (a : ℤ) ≤ min (A.upper 0) (B.upper 0) - max (A.lower 0) (B.lower 0))
    (hN : (a : ℤ) ≤ min (s + hA) (t + hB) - max s t) :
    FatRectangularFaceAdjacent a (tailPrismBox s hA A) (tailPrismBox t hB B) := by
  refine ⟨2, hFace, ?_⟩
  intro j hj
  fin_cases j
  · exact hN
  · exact hX
  · exact (hj rfl).elim

theorem column_stem_contact (a : ℕ) (q : Site 2) (start level s : ℤ) (height length : ℕ)
    (hH : a ≤ length) (hNormal : start ≤ level ∧ level + (length : ℤ) ≤ start + height)
    (hY : q 1 + (a : ℤ) ≤ s ∨ s + (a : ℤ) ≤ q 1) :
    FatRectangularFaceAdjacent a (tailPrismBox start height (square a q))
      (tailPrismBox level length (stem a q s)) := by
  apply tail_fat_y a _ _ _ _ _ _ ?_ ?_ ?_
  · by_cases h : q 1 + a ≤ s
    · exact Or.inl (by simp [stem, h, square, rectangle])
    · exact Or.inr (by simp [stem, h, square, rectangle])
  · by_cases h : q 1 + a ≤ s <;> simp [stem, h, square, rectangle]
  · rw [min_eq_right hNormal.2, max_eq_right hNormal.1]
    simpa only [add_sub_cancel_left] using Int.ofNat_le.mpr hH

theorem stem_spine_contact (a : ℕ) (q : Site 2) (level left right s : ℤ) (length : ℕ)
    (hH : a ≤ length) (hX : left ≤ q 0 ∧ q 0 + (a : ℤ) ≤ right) :
    FatRectangularFaceAdjacent a (tailPrismBox level length (stem a q s))
      (tailPrismBox level length (spine a left right s)) := by
  apply tail_fat_y a _ _ _ _ _ _ ?_ ?_ ?_
  · by_cases h : q 1 + a ≤ s
    · exact Or.inl (by simp [stem, h, spine, rectangle])
    · exact Or.inr (by simp [stem, h, spine, rectangle])
  · by_cases h : q 1 + a ≤ s <;>
      simp only [stem, h, if_true, if_false, spine, rectangle, Matrix.cons_val_zero,
        min_eq_left hX.2, max_eq_left hX.1, add_sub_cancel_left, le_refl]
  · simpa only [min_self, max_self, add_sub_cancel_left] using Int.ofNat_le.mpr hH

theorem connected {κ : Type} (a : ℕ) (q : κ → Site 2) (start : κ → ℤ) (height : κ → ℕ)
    (level : ℤ) (length : ℕ) (left right s : ℤ) (hH : a ≤ length)
    (hNormal : ∀ i, start i ≤ level ∧ level + (length : ℤ) ≤ start i + height i)
    (hX : ∀ i, left ≤ q i 0 ∧ q i 0 + (a : ℤ) ≤ right)
    (hY : ∀ i, q i 1 + (a : ℤ) ≤ s ∨ s + (a : ℤ) ≤ q i 1) :
    ∀ i, Relation.ReflTransGen (fun i j => FatRectangularFaceAdjacent a
      (cell a q start height level length left right s i) (cell a q start height level length left right s j))
      (.inr (.inr ())) i := by
  intro i
  cases i with
  | inl i =>
    have hp : Relation.ReflTransGen (fun i j : Index κ => FatRectangularFaceAdjacent a
        (cell a q start height level length left right s i) (cell a q start height level length left right s j))
        (.inr (.inr ())) (.inr (.inl i)) :=
      Relation.ReflTransGen.single (fatRectangularFaceAdjacent_symm _
        (stem_spine_contact a (q i) level left right s length hH (hX i)))
    exact hp.tail
      (fatRectangularFaceAdjacent_symm _ (column_stem_contact a (q i) (start i) level s (height i) length hH (hNormal i) (hY i)))
  | inr i =>
    cases i with
    | inl i => exact Relation.ReflTransGen.single (fatRectangularFaceAdjacent_symm _
        (stem_spine_contact a (q i) level left right s length hH (hX i)))
    | inr i => cases i; exact .refl

theorem cells_fat {κ : Type} (a : ℕ) (q : κ → Site 2) (start : κ → ℤ) (height : κ → ℕ)
    (level : ℤ) (length : ℕ) (left right s : ℤ) (hH : a ≤ length)
    (hNormal : ∀ i, start i ≤ level ∧ level + (length : ℤ) ≤ start i + height i)
    (hWidth : (a : ℤ) ≤ right - left)
    (hY : ∀ i, q i 1 + (a : ℤ) + a ≤ s ∨ s + (a : ℤ) + a ≤ q i 1) :
    ∀ i j, (a : ℤ) ≤ (cell a q start height level length left right s i).upper j -
      (cell a q start height level length left right s i).lower j := by
  intro i j
  cases i with
  | inl i =>
    refine Fin.cases ?_ (fun j => ?_) j
    · change (a : ℤ) ≤ start i + (height i : ℤ) - start i
      have hh := Int.ofNat_le.mpr hH
      have hn := hNormal i
      omega
    · change (a : ℤ) ≤ q i j + a - q i j
      omega
  | inr i =>
    cases i with
    | inl i =>
      refine Fin.cases ?_ (fun j => ?_) j
      · change (a : ℤ) ≤ level + (length : ℤ) - level
        have hh := Int.ofNat_le.mpr hH
        omega
      · change (a : ℤ) ≤ (stem a (q i) s).upper j - (stem a (q i) s).lower j
        fin_cases j
        · by_cases hb : q i 1 + a ≤ s
          · simp only [stem, if_pos hb]
            change (a : ℤ) ≤ q i 0 + a - q i 0
            omega
          · simp only [stem, if_neg hb]
            change (a : ℤ) ≤ q i 0 + a - q i 0
            omega
        · by_cases hb : q i 1 + a ≤ s
          · simp only [stem, if_pos hb]
            change (a : ℤ) ≤ s - (q i 1 + a)
            rcases hY i with h | h <;> omega
          · simp only [stem, if_neg hb]
            change (a : ℤ) ≤ q i 1 - (s + a)
            rcases hY i with h | h <;> omega
    | inr i =>
      refine Fin.cases ?_ (fun j => ?_) j
      · change (a : ℤ) ≤ level + (length : ℤ) - level
        have hh := Int.ofNat_le.mpr hH
        omega
      · fin_cases j
        · exact hWidth
        · change (a : ℤ) ≤ s + a - s
          omega

theorem cells_phase {κ : Type} (a : ℕ) (q : κ → Site 2) (start : κ → ℤ) (height : κ → ℕ)
    (level : ℤ) (length : ℕ) (left right s : ℤ) (base : Site 2)
    (hStart : ∀ i, Int.ModEq (a : ℤ) (start i) level) (hHeight : ∀ i, (a : ℤ) ∣ height i)
    (hLength : (a : ℤ) ∣ length)
    (hQ : ∀ i j, Int.ModEq (a : ℤ) (q i j) (base j))
    (hLeft : Int.ModEq (a : ℤ) left (base 0)) (hRight : Int.ModEq (a : ℤ) right (base 0))
    (hS : Int.ModEq (a : ℤ) s (base 1)) :
    ∀ i j, Int.ModEq (a : ℤ) ((cell a q start height level length left right s i).lower j)
        (Fin.cons (α := fun _ : Fin 3 => ℤ) level base j) ∧
      Int.ModEq (a : ℤ) ((cell a q start height level length left right s i).upper j)
        (Fin.cons (α := fun _ : Fin 3 => ℤ) level base j) := by
  have hA : Int.ModEq (a : ℤ) (a : ℤ) 0 := Int.modEq_zero_iff_dvd.mpr (dvd_refl _)
  have hQA (i : κ) (j : Fin 2) : Int.ModEq (a : ℤ) (q i j + a) (base j) := by
    simpa only [add_zero] using (hQ i j).add hA
  have hSA : Int.ModEq (a : ℤ) (s + a) (base 1) := by simpa only [add_zero] using hS.add hA
  have hL : Int.ModEq (a : ℤ) (level + length) level := by
    simpa only [add_zero] using (Int.ModEq.refl level).add (Int.modEq_zero_iff_dvd.mpr hLength)
  intro i j
  cases i with
  | inl i =>
    refine Fin.cases ?_ (fun j => ?_) j
    · refine ⟨hStart i, ?_⟩
      simpa only [cell, Sum.elim_inl, tailPrismBox, Fin.cons_zero, add_zero] using
        (hStart i).add (Int.modEq_zero_iff_dvd.mpr (hHeight i))
    · exact ⟨hQ i j, hQA i j⟩
  | inr i =>
    cases i with
    | inl i =>
      refine Fin.cases ⟨Int.ModEq.refl _, hL⟩ (fun j => ?_) j
      fin_cases j
      · by_cases hb : q i 1 + a ≤ s <;>
          simpa only [cell, Sum.elim_inr, Sum.elim_inl, tailPrismBox, Fin.cons_succ,
            stem, hb, if_true, if_false, rectangle, Matrix.cons_val_zero] using ⟨hQ i 0, hQA i 0⟩
      · by_cases hb : q i 1 + a ≤ s
        · simpa only [cell, Sum.elim_inr, Sum.elim_inl, tailPrismBox, Fin.cons_succ,
            stem, if_pos hb, rectangle, Matrix.cons_val_one, Matrix.cons_val_zero] using ⟨hQA i 1, hS⟩
        · simpa only [cell, Sum.elim_inr, Sum.elim_inl, tailPrismBox, Fin.cons_succ,
            stem, if_neg hb, rectangle, Matrix.cons_val_one, Matrix.cons_val_zero] using ⟨hSA, hQ i 1⟩
    | inr i =>
      refine Fin.cases ⟨Int.ModEq.refl _, hL⟩ (fun j => ?_) j
      fin_cases j
      · exact ⟨hLeft, hRight⟩
      · exact ⟨hS, hSA⟩

theorem exists_positive_tiling {κ : Type} [Fintype κ] {P : Finset (Box 3)} (R : ↥P)
    (a : ℕ) (ha : 0 < a) (q : κ → Site 2) (start : κ → ℤ) (height : κ → ℕ)
    (level : ℤ) (length : ℕ) (left right s : ℤ) (base : Site 2)
    (hR : ∀ j, (R.val j : ℤ) ∣ a) (hH : a ≤ length)
    (hNormal : ∀ i, start i ≤ level ∧ level + (length : ℤ) ≤ start i + height i)
    (hWidth : (a : ℤ) ≤ right - left)
    (hX : Pairwise fun i j => q i 0 + (a : ℤ) ≤ q j 0 ∨ q j 0 + (a : ℤ) ≤ q i 0)
    (hY : ∀ i, q i 1 + (a : ℤ) + a ≤ s ∨ s + (a : ℤ) + a ≤ q i 1)
    (hStart : ∀ i, Int.ModEq (a : ℤ) (start i) level) (hHeight : ∀ i, (a : ℤ) ∣ height i)
    (hLength : (a : ℤ) ∣ length) (hQ : ∀ i j, Int.ModEq (a : ℤ) (q i j) (base j))
    (hLeft : Int.ModEq (a : ℤ) left (base 0)) (hRight : Int.ModEq (a : ℤ) right (base 0))
    (hS : Int.ModEq (a : ℤ) s (base 1)) :
    FiniteRegionTiling P (Finset.univ.biUnion (fun i => (cell a q start height level length left right s i).finsetCells)) := by
  classical
  have hY' (i : κ) : q i 1 + (a : ℤ) ≤ s ∨ s + (a : ℤ) ≤ q i 1 := by
    rcases hY i with h | h
    · exact Or.inl (by omega)
    · exact Or.inr (by omega)
  apply FiniteRegionTiling.biUnion
  · intro i _ j _ hij
    exact cells_disjoint a q start height level length left right s hX hY' hij
  · intro i _
    have hFat := cells_fat a q start height level length left right s hH hNormal hWidth hY i
    have hPh := cells_phase a q start height level length left right s base hStart hHeight hLength hQ hLeft hRight hS i
    have hOrd (j : Fin 3) : (cell a q start height level length left right s i).lower j ≤
        (cell a q start height level length left right s i).upper j := by have := hFat j; omega
    have hDiv (j : Fin 3) : (R.val j : ℤ) ∣ (cell a q start height level length left right s i).upper j -
        (cell a q start height level length left right s i).lower j :=
      (hR j).trans (Int.modEq_iff_dvd.mp ((hPh j).1.trans (hPh j).2.symm))
    obtain ⟨tiles, _, hDisj, hCover⟩ := exists_multipleGridTiling _ R hOrd hDiv
    exact ⟨tiles, hDisj, hCover⟩

end ContinuousRectangleTilings.PrivateColumnComb
