import Theorems.RectangleTilingsTerminalEscapeExterior

/-!
# A private disjoint chart retaining the literal terminal room

The source and target legs are each split into their original core and
two extensions. The seventh primitive is the actual intervening bridge.
Empty extensions can subsequently be omitted. No remote endpoint plane
is propagated through the terminal room.
-/

set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section

namespace ContinuousRectangleTilings.TerminalEscapePartition

open TerminalEscapes SparseDetours

def rectangle (left right lower upper : ℤ) : HalfOpenLatticeBox 2 :=
  ⟨![left, lower], ![right, upper]⟩

def verticalPart (left right lower coreLower coreUpper upper : ℤ) : Fin 3 → HalfOpenLatticeBox 2 :=
  ![rectangle left right coreLower coreUpper,
    rectangle left right lower coreLower,
    rectangle left right coreUpper upper]

theorem verticalPart_cover (left right lower coreLower coreUpper upper : ℤ)
    (hLo : lower ≤ coreLower) (hCore : coreLower ≤ coreUpper) (hHi : coreUpper ≤ upper) :
    Finset.univ.biUnion (fun k => (verticalPart left right lower coreLower coreUpper upper k).finsetCells) =
      (rectangle left right lower upper).finsetCells := by
  ext u
  constructor
  · intro h
    obtain ⟨k, _, hk⟩ := Finset.mem_biUnion.mp h
    have hx := ((verticalPart left right lower coreLower coreUpper upper k).mem_finsetCells_iff u).mp hk 0
    have hy := ((verticalPart left right lower coreLower coreUpper upper k).mem_finsetCells_iff u).mp hk 1
    rw [HalfOpenLatticeBox.mem_finsetCells_iff]
    intro j
    fin_cases j
    · fin_cases k <;> exact hx
    · change lower ≤ u 1 ∧ u 1 < upper
      fin_cases k <;> dsimp [verticalPart, rectangle] at hy <;> omega
  · intro h
    have hx := ((rectangle left right lower upper).mem_finsetCells_iff u).mp h 0
    have hy := ((rectangle left right lower upper).mem_finsetCells_iff u).mp h 1
    change lower ≤ u 1 ∧ u 1 < upper at hy
    by_cases hl : u 1 < coreLower
    · refine Finset.mem_biUnion.mpr ⟨1, Finset.mem_univ _, ?_⟩
      rw [HalfOpenLatticeBox.mem_finsetCells_iff]
      intro j
      fin_cases j
      · exact hx
      · change lower ≤ u 1 ∧ u 1 < coreLower
        exact ⟨hy.1, hl⟩
    by_cases hh : u 1 < coreUpper
    · refine Finset.mem_biUnion.mpr ⟨0, Finset.mem_univ _, ?_⟩
      rw [HalfOpenLatticeBox.mem_finsetCells_iff]
      intro j
      fin_cases j
      · exact hx
      · change coreLower ≤ u 1 ∧ u 1 < coreUpper
        exact ⟨by omega, hh⟩
    · refine Finset.mem_biUnion.mpr ⟨2, Finset.mem_univ _, ?_⟩
      rw [HalfOpenLatticeBox.mem_finsetCells_iff]
      intro j
      fin_cases j
      · exact hx
      · change coreUpper ≤ u 1 ∧ u 1 < upper
        exact ⟨by omega, hy.2⟩

theorem verticalPart_disjoint (left right lower coreLower coreUpper upper : ℤ)
    (hCore : coreLower ≤ coreUpper) :
    Pairwise fun i j => Disjoint (verticalPart left right lower coreLower coreUpper upper i).finsetCells
      (verticalPart left right lower coreLower coreUpper upper j).finsetCells := by
  intro i j hij
  apply Finset.disjoint_left.mpr
  intro u hui huj
  have hi := ((verticalPart left right lower coreLower coreUpper upper i).mem_finsetCells_iff u).mp hui 1
  have hj := ((verticalPart left right lower coreLower coreUpper upper j).mem_finsetCells_iff u).mp huj 1
  fin_cases i <;> fin_cases j
  all_goals first | exact hij rfl | (dsimp [verticalPart, rectangle] at hi hj; omega)

def sourcePart (a : ℕ) (T : HalfOpenLatticeBox 2) (y : ℤ) : Fin 3 → HalfOpenLatticeBox 2 :=
  verticalPart (T.lower 0) (T.upper 0) (min (T.lower 1) y) (T.lower 1) (T.upper 1) (max (T.upper 1) (y + a))

def targetPart (a : ℕ) (q : Site 2) (y : ℤ) : Fin 3 → HalfOpenLatticeBox 2 :=
  verticalPart (q 0) (q 0 + a) (min (q 1) y) (q 1) (q 1 + a) (max (q 1 + a) (y + a))

def corridor (a : ℕ) (T : HalfOpenLatticeBox 2) (q : Site 2) (y : ℤ) : HalfOpenLatticeBox 2 :=
  if T.upper 0 ≤ q 0 then rectangle (T.upper 0) (q 0) y (y + a)
    else rectangle (q 0 + a) (T.lower 0) y (y + a)

abbrev Index := Fin 3 ⊕ (Fin 3 ⊕ Unit)

def primitive (a : ℕ) (T : HalfOpenLatticeBox 2) (q : Site 2) (y : ℤ) : Index → HalfOpenLatticeBox 2 :=
  Sum.elim (sourcePart a T y) (Sum.elim (targetPart a q y) (fun _ => corridor a T q y))

@[simp] theorem primitive_source (a : ℕ) (T : HalfOpenLatticeBox 2) (q : Site 2) (y : ℤ) :
    primitive a T q y (.inl 0) = T := by
  apply HalfOpenLatticeBox.ext <;> funext j <;> fin_cases j <;> rfl

@[simp] theorem primitive_target (a : ℕ) (T : HalfOpenLatticeBox 2) (q : Site 2) (y : ℤ) :
    primitive a T q y (.inr (.inl 0)) = square a q := by
  apply HalfOpenLatticeBox.ext <;> funext j <;> fin_cases j <;> rfl

theorem sourcePart_cover (a : ℕ) (T : HalfOpenLatticeBox 2) (y : ℤ) (hT : T.lower 1 ≤ T.upper 1) :
    Finset.univ.biUnion (fun k => (sourcePart a T y k).finsetCells) = (sourceLeg a T y).finsetCells :=
  verticalPart_cover _ _ _ _ _ _ (min_le_left _ _) hT (le_max_left _ _)

theorem targetPart_cover (a : ℕ) (q : Site 2) (y : ℤ) :
    Finset.univ.biUnion (fun k => (targetPart a q y k).finsetCells) =
      (CombPlacement.branch a (q 0) (q 1) y).finsetCells := by
  have he := verticalPart_cover (q 0) (q 0 + a) (min (q 1) y) (q 1) (q 1 + a)
    (max (q 1 + a) (y + a)) (min_le_left _ _) (by omega) (le_max_left _ _)
  have hBox : rectangle (q 0) (q 0 + a) (min (q 1) y) (max (q 1 + a) (y + a)) =
      CombPlacement.branch a (q 0) (q 1) y := by
    apply HalfOpenLatticeBox.ext <;> funext j <;> fin_cases j
    · rfl
    · rfl
    · rfl
    · exact max_add_add_right _ _ _
  rw [hBox] at he
  exact he

theorem verticalPart_xbounds (left right lower coreLower coreUpper upper : ℤ) (k : Fin 3)
    (u : Site 2) (hu : u ∈ (verticalPart left right lower coreLower coreUpper upper k).finsetCells) :
    left ≤ u 0 ∧ u 0 < right := by
  have hh := ((verticalPart left right lower coreLower coreUpper upper k).mem_finsetCells_iff u).mp hu 0
  fin_cases k <;> exact hh

theorem primitive_disjoint (a : ℕ) (T : HalfOpenLatticeBox 2) (q : Site 2) (y : ℤ)
    (hT : T.lower 1 ≤ T.upper 1)
    (hX : T.upper 0 ≤ q 0 ∨ q 0 + (a : ℤ) ≤ T.lower 0) :
    Pairwise fun i j => Disjoint (primitive a T q y i).finsetCells (primitive a T q y j).finsetCells := by
  have hST (i j : Fin 3) : Disjoint (sourcePart a T y i).finsetCells (targetPart a q y j).finsetCells := by
    apply Finset.disjoint_left.mpr
    intro u hu hv
    have hi := verticalPart_xbounds _ _ _ _ _ _ i u hu
    have hj := verticalPart_xbounds _ _ _ _ _ _ j u hv
    rcases hX with h | h <;> omega
  have hSC (i : Fin 3) : Disjoint (sourcePart a T y i).finsetCells (corridor a T q y).finsetCells := by
    apply Finset.disjoint_left.mpr
    intro u hu hv
    have hi := verticalPart_xbounds _ _ _ _ _ _ i u hu
    have hj := (((corridor a T q y).mem_finsetCells_iff u).mp hv) 0
    by_cases hb : T.upper 0 ≤ q 0
    · simp only [corridor, if_pos hb, rectangle, Matrix.cons_val_zero] at hj
      omega
    · simp only [corridor, if_neg hb, rectangle, Matrix.cons_val_zero] at hj
      omega
  have hTC (i : Fin 3) : Disjoint (targetPart a q y i).finsetCells (corridor a T q y).finsetCells := by
    apply Finset.disjoint_left.mpr
    intro u hu hv
    have hi := verticalPart_xbounds _ _ _ _ _ _ i u hu
    have hj := (((corridor a T q y).mem_finsetCells_iff u).mp hv) 0
    by_cases hb : T.upper 0 ≤ q 0
    · simp only [corridor, if_pos hb, rectangle, Matrix.cons_val_zero] at hj
      omega
    · simp only [corridor, if_neg hb, rectangle, Matrix.cons_val_zero] at hj
      omega
  intro i j hij
  cases i with
  | inl i =>
    cases j with
    | inl j => exact verticalPart_disjoint _ _ _ _ _ _ hT (by intro h; exact hij (congrArg Sum.inl h))
    | inr j =>
      cases j with
      | inl j => exact hST i j
      | inr j => exact hSC i
  | inr i =>
    cases j with
    | inl j =>
      cases i with
      | inl i => exact (hST j i).symm
      | inr i => exact (hSC j).symm
    | inr j =>
      cases i with
      | inl i =>
        cases j with
        | inl j => exact verticalPart_disjoint _ _ _ _ _ _ (by omega) (by intro h; exact hij (congrArg (fun x => Sum.inr (Sum.inl x)) h))
        | inr j => exact hTC i
      | inr i =>
        cases j with
        | inr j => exact (hij (by cases i; cases j; rfl)).elim
        | inl j => exact (hTC j).symm
theorem bridge_legs_corridor_cover (a : ℕ) (T : HalfOpenLatticeBox 2) (q : Site 2) (y : ℤ)
    (hTX : T.lower 0 ≤ T.upper 0)
    (hX : T.upper 0 ≤ q 0 ∨ q 0 + (a : ℤ) ≤ T.lower 0) :
    ((sourceLeg a T y).finsetCells ∪ (CombPlacement.branch a (q 0) (q 1) y).finsetCells) ∪
      (corridor a T q y).finsetCells = cells a T q y := by
  have hSource (u : Site 2) (hx : T.lower 0 ≤ u 0 ∧ u 0 < T.upper 0)
      (hy : y ≤ u 1 ∧ u 1 < y + a) : u ∈ (sourceLeg a T y).finsetCells := by
    rw [HalfOpenLatticeBox.mem_finsetCells_iff]
    intro j
    fin_cases j
    · exact hx
    · have hb := common_band a T q y 0
      change min (T.lower 1) y ≤ u 1 ∧ u 1 < max (T.upper 1) (y + a)
      exact ⟨hb.1.trans hy.1, hy.2.trans_le hb.2⟩
  have hTarget (u : Site 2) (hx : q 0 ≤ u 0 ∧ u 0 < q 0 + a)
      (hy : y ≤ u 1 ∧ u 1 < y + a) : u ∈ (CombPlacement.branch a (q 0) (q 1) y).finsetCells := by
    rw [HalfOpenLatticeBox.mem_finsetCells_iff]
    intro j
    fin_cases j
    · exact hx
    · have hb := common_band a T q y 2
      exact ⟨hb.1.trans hy.1, hy.2.trans_le hb.2⟩
  have hCorr (u : Site 2) (hx : if T.upper 0 ≤ q 0 then T.upper 0 ≤ u 0 ∧ u 0 < q 0
      else q 0 + a ≤ u 0 ∧ u 0 < T.lower 0) (hy : y ≤ u 1 ∧ u 1 < y + a) :
      u ∈ (corridor a T q y).finsetCells := by
    rw [HalfOpenLatticeBox.mem_finsetCells_iff]
    intro j
    by_cases hb : T.upper 0 ≤ q 0
    · simp only [if_pos hb] at hx
      fin_cases j
      · simpa only [corridor, if_pos hb, rectangle, Matrix.cons_val_zero] using hx
      · simpa only [corridor, if_pos hb, rectangle, Matrix.cons_val_one] using hy
    · simp only [if_neg hb] at hx
      fin_cases j
      · simpa only [corridor, if_neg hb, rectangle, Matrix.cons_val_zero] using hx
      · simpa only [corridor, if_neg hb, rectangle, Matrix.cons_val_one] using hy
  ext u
  constructor
  · intro h
    rcases Finset.mem_union.mp h with h | h
    · rcases Finset.mem_union.mp h with h | h
      · exact piece_subset_cells a T q y 0 h
      · exact piece_subset_cells a T q y 2 h
    · have hx := (((corridor a T q y).mem_finsetCells_iff u).mp h) 0
      have hy := (((corridor a T q y).mem_finsetCells_iff u).mp h) 1
      refine piece_subset_cells a T q y 1 ?_
      rw [HalfOpenLatticeBox.mem_finsetCells_iff]
      intro j
      by_cases hb : T.upper 0 ≤ q 0
      · simp only [corridor, if_pos hb, rectangle, Matrix.cons_val_zero, Matrix.cons_val_one] at hx hy
        fin_cases j
        · change min (T.lower 0) (q 0) ≤ u 0 ∧ u 0 < max (T.upper 0) (q 0 + a)
          have hl := min_le_left (T.lower 0) (q 0)
          have hh := le_max_right (T.upper 0) (q 0 + a)
          omega
        · exact hy
      · simp only [corridor, if_neg hb, rectangle, Matrix.cons_val_zero, Matrix.cons_val_one] at hx hy
        fin_cases j
        · change min (T.lower 0) (q 0) ≤ u 0 ∧ u 0 < max (T.upper 0) (q 0 + a)
          have hl := min_le_right (T.lower 0) (q 0)
          have hh := le_max_left (T.upper 0) (q 0 + a)
          omega
        · exact hy
  · intro hu
    obtain ⟨k, _, hk⟩ := Finset.mem_biUnion.mp hu
    fin_cases k
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ hk)
    · have hx := (((piece a T q y 1).mem_finsetCells_iff u).mp hk) 0
      have hy := (((piece a T q y 1).mem_finsetCells_iff u).mp hk) 1
      change min (T.lower 0) (q 0) ≤ u 0 ∧ u 0 < max (T.upper 0) (q 0 + a) at hx
      change y ≤ u 1 ∧ u 1 < y + a at hy
      by_cases hb : T.upper 0 ≤ q 0
      · rw [min_eq_left (hTX.trans hb), max_eq_right (by omega)] at hx
        by_cases hs : u 0 < T.upper 0
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ (hSource u ⟨hx.1, hs⟩ hy))
        by_cases hc : u 0 < q 0
        · exact Finset.mem_union_right _ (hCorr u (by simpa only [if_pos hb] using (show T.upper 0 ≤ u 0 ∧ u 0 < q 0 by omega)) hy)
        · exact Finset.mem_union_left _ (Finset.mem_union_right _ (hTarget u ⟨by omega, hx.2⟩ hy))
      · have hr : q 0 + (a : ℤ) ≤ T.lower 0 := hX.resolve_left hb
        rw [min_eq_right (by omega), max_eq_left (hr.trans hTX)] at hx
        by_cases hs : u 0 < q 0 + a
        · exact Finset.mem_union_left _ (Finset.mem_union_right _ (hTarget u ⟨hx.1, hs⟩ hy))
        by_cases hc : u 0 < T.lower 0
        · exact Finset.mem_union_right _ (hCorr u (by simpa only [if_neg hb] using (show q 0 + a ≤ u 0 ∧ u 0 < T.lower 0 by omega)) hy)
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ (hSource u ⟨by omega, hx.2⟩ hy))
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ hk)

theorem primitive_cover (a : ℕ) (T : HalfOpenLatticeBox 2) (q : Site 2) (y : ℤ)
    (hT : ∀ j, T.lower j ≤ T.upper j)
    (hX : T.upper 0 ≤ q 0 ∨ q 0 + (a : ℤ) ≤ T.lower 0) :
    Finset.univ.biUnion (fun i => (primitive a T q y i).finsetCells) = cells a T q y := by
  have hSource (u : Site 2) : (∃ k, u ∈ (sourcePart a T y k).finsetCells) ↔ u ∈ (sourceLeg a T y).finsetCells := by
    rw [← sourcePart_cover a T y (hT 1)]
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
  have hTarget (u : Site 2) : (∃ k, u ∈ (targetPart a q y k).finsetCells) ↔
      u ∈ (CombPlacement.branch a (q 0) (q 1) y).finsetCells := by
    rw [← targetPart_cover a q y]
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
  rw [← bridge_legs_corridor_cover a T q y (hT 0) hX]
  ext u
  constructor
  · intro h
    obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp h
    cases i with
    | inl i => exact Finset.mem_union_left _ (Finset.mem_union_left _ ((hSource u).mp ⟨i, hi⟩))
    | inr i =>
      cases i with
      | inl i => exact Finset.mem_union_left _ (Finset.mem_union_right _ ((hTarget u).mp ⟨i, hi⟩))
      | inr i => exact Finset.mem_union_right _ hi
  · intro h
    rcases Finset.mem_union.mp h with h | h
    · rcases Finset.mem_union.mp h with h | h
      · obtain ⟨i, hi⟩ := (hSource u).mpr h
        exact Finset.mem_biUnion.mpr ⟨.inl i, Finset.mem_univ _, hi⟩
      · obtain ⟨i, hi⟩ := (hTarget u).mpr h
        exact Finset.mem_biUnion.mpr ⟨.inr (.inl i), Finset.mem_univ _, hi⟩
    · exact Finset.mem_biUnion.mpr ⟨.inr (.inr ()), Finset.mem_univ _, h⟩

theorem primitive_phase (M a : ℕ) (T : HalfOpenLatticeBox 2) (q base : Site 2) (y : ℤ)
    (ha : (M : ℤ) ∣ a)
    (hT : ∀ j, Int.ModEq (M : ℤ) (T.lower j) (base j) ∧ Int.ModEq (M : ℤ) (T.upper j) (base j))
    (hQ : ∀ j, Int.ModEq (M : ℤ) (q j) (base j)) (hy : Int.ModEq (M : ℤ) y (base 1)) :
    ∀ i j, Int.ModEq (M : ℤ) ((primitive a T q y i).lower j) (base j) ∧
      Int.ModEq (M : ℤ) ((primitive a T q y i).upper j) (base j) := by
  have hPieces := pieces_phase M a T q base y ha hT hQ hy
  have ha0 : Int.ModEq (M : ℤ) (a : ℤ) 0 := Int.modEq_zero_iff_dvd.mpr ha
  have hQA (j : Fin 2) : Int.ModEq (M : ℤ) (q j + a) (base j) := by
    simpa only [add_zero] using (hQ j).add ha0
  have hyA : Int.ModEq (M : ℤ) (y + a) (base 1) := by simpa only [add_zero] using hy.add ha0
  intro i j
  cases i with
  | inl k =>
    fin_cases k <;> fin_cases j
    · exact hT 0
    · exact hT 1
    · exact hT 0
    · exact ⟨(hPieces 0 1).1, (hT 1).1⟩
    · exact hT 0
    · exact ⟨(hT 1).2, (hPieces 0 1).2⟩
  | inr i =>
    cases i with
    | inl k =>
      fin_cases k <;> fin_cases j
      · exact ⟨hQ 0, hQA 0⟩
      · exact ⟨hQ 1, hQA 1⟩
      · exact ⟨hQ 0, hQA 0⟩
      · exact ⟨(hPieces 2 1).1, hQ 1⟩
      · exact ⟨hQ 0, hQA 0⟩
      · change Int.ModEq (M : ℤ) (q 1 + a) (base 1) ∧
          Int.ModEq (M : ℤ) (max (q 1 + a) (y + a)) (base 1)
        rw [max_add_add_right]
        exact ⟨hQA 1, (hPieces 2 1).2⟩
    | inr i =>
      by_cases hb : T.upper 0 ≤ q 0
      · fin_cases j
        · simpa only [primitive, Sum.elim_inr, corridor, if_pos hb, rectangle, Matrix.cons_val_zero] using
            (show Int.ModEq (M : ℤ) (T.upper 0) (base 0) ∧ Int.ModEq (M : ℤ) (q 0) (base 0) from ⟨(hT 0).2, hQ 0⟩)
        · simpa only [primitive, Sum.elim_inr, corridor, if_pos hb, rectangle, Matrix.cons_val_one] using ⟨hy, hyA⟩
      · fin_cases j
        · simpa only [primitive, Sum.elim_inr, corridor, if_neg hb, rectangle, Matrix.cons_val_zero] using
            (show Int.ModEq (M : ℤ) (q 0 + a) (base 0) ∧ Int.ModEq (M : ℤ) (T.lower 0) (base 0) from ⟨hQA 0, (hT 0).1⟩)
        · simpa only [primitive, Sum.elim_inr, corridor, if_neg hb, rectangle, Matrix.cons_val_one] using ⟨hy, hyA⟩

theorem primitive_side_divisible (M a : ℕ) (T : HalfOpenLatticeBox 2) (q : Site 2) (y : ℤ)
    (ha : (M : ℤ) ∣ a) (hT : ∀ j, (M : ℤ) ∣ T.upper j - T.lower j)
    (hQ : ∀ j, Int.ModEq (M : ℤ) (q j) (T.lower j)) (hy : Int.ModEq (M : ℤ) y (T.lower 1)) :
    ∀ i j, (M : ℤ) ∣ (primitive a T q y i).upper j - (primitive a T q y i).lower j := by
  intro i j
  have hh := primitive_phase M a T q T.lower y ha
    (fun j => ⟨Int.ModEq.refl _, (Int.modEq_iff_dvd.mpr (hT j)).symm⟩) hQ hy i j
  exact Int.modEq_iff_dvd.mp (hh.1.trans hh.2.symm)

def live (a : ℕ) (T : HalfOpenLatticeBox 2) (q : Site 2) (y : ℤ) : Finset Index := by
  classical
  exact Finset.univ.filter (fun i => ∀ j, (primitive a T q y i).lower j < (primitive a T q y i).upper j)

@[simp] theorem mem_live (a : ℕ) (T : HalfOpenLatticeBox 2) (q : Site 2) (y : ℤ) (i : Index) :
    i ∈ live a T q y ↔ ∀ j, (primitive a T q y i).lower j < (primitive a T q y i).upper j := by
  classical
  simp [live]

theorem live_card_le (a : ℕ) (T : HalfOpenLatticeBox 2) (q : Site 2) (y : ℤ) : (live a T q y).card ≤ 7 := by
  have hh := Finset.card_le_univ (live a T q y)
  simpa only [Index, Fintype.card_sum, Fintype.card_fin, Fintype.card_unit] using hh

theorem live_cover (a : ℕ) (T : HalfOpenLatticeBox 2) (q : Site 2) (y : ℤ)
    (hT : ∀ j, T.lower j ≤ T.upper j)
    (hX : T.upper 0 ≤ q 0 ∨ q 0 + (a : ℤ) ≤ T.lower 0) :
    (live a T q y).biUnion (fun i => (primitive a T q y i).finsetCells) = cells a T q y := by
  rw [← primitive_cover a T q y hT hX]
  ext u
  constructor
  · intro h
    obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp h
    exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hi⟩
  · intro h
    obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp h
    refine Finset.mem_biUnion.mpr ⟨i, (mem_live _ _ _ _ _).mpr ?_, hi⟩
    intro j
    have hh := (((primitive a T q y i).mem_finsetCells_iff u).mp hi) j
    exact hh.1.trans_lt hh.2

theorem live_fat (a : ℕ) (T : HalfOpenLatticeBox 2) (q : Site 2) (y : ℤ)
    (hT : ∀ j, (a : ℤ) ∣ T.upper j - T.lower j)
    (hQ : ∀ j, Int.ModEq (a : ℤ) (q j) (T.lower j)) (hy : Int.ModEq (a : ℤ) y (T.lower 1)) :
    ∀ i ∈ live a T q y, ∀ j, (a : ℤ) ≤ (primitive a T q y i).upper j - (primitive a T q y i).lower j := by
  intro i hi j
  apply Int.le_of_dvd ?_ (primitive_side_divisible a a T q y (dvd_refl _) hT hQ hy i j)
  have hh := (mem_live _ _ _ _ _).mp hi j
  omega

end ContinuousRectangleTilings.TerminalEscapePartition
