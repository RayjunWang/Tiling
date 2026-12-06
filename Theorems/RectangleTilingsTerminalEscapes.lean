import Theorems.RectangleTilingsCombPlacement

/-!
# Literal three-piece terminal escapes

A source room and its private column have globally clear transverse
projections against the foreign columns. A bounded search supplies one
clear horizontal bridge. The resulting three boxes share that actual
horizontal band; no unverified planar detour is assumed.
-/

set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section

namespace ContinuousRectangleTilings.TerminalEscapes

open SparseDetours

def sourceLeg (a : ℕ) (T : HalfOpenLatticeBox 2) (y : ℤ) : HalfOpenLatticeBox 2 :=
  ⟨![T.lower 0, min (T.lower 1) y], ![T.upper 0, max (T.upper 1) (y + a)]⟩

def bridge (a : ℕ) (T : HalfOpenLatticeBox 2) (q : Site 2) (y : ℤ) : HalfOpenLatticeBox 2 :=
  ⟨![min (T.lower 0) (q 0), y], ![max (T.upper 0) (q 0 + a), y + a]⟩

def piece (a : ℕ) (T : HalfOpenLatticeBox 2) (q : Site 2) (y : ℤ) : Fin 3 → HalfOpenLatticeBox 2 :=
  ![sourceLeg a T y, bridge a T q y, CombPlacement.branch a (q 0) (q 1) y]

def expanded (B : HalfOpenLatticeBox 2) (g : ℕ) : HalfOpenLatticeBox 2 :=
  ⟨fun j => B.lower j - g, fun j => B.upper j + g⟩

theorem expanded_margin (a g : ℕ) (B : HalfOpenLatticeBox 2) (p : Site 2)
    (hp : ∀ j, B.lower j ≤ p j ∧ p j + (a : ℤ) ≤ B.upper j) :
    BoundaryMargin a g (expanded B g) p := by
  intro j
  have hh := hp j
  change B.lower j - (g : ℤ) + g ≤ p j ∧ p j + (a : ℤ) + g ≤ B.upper j + g
  omega

theorem source_mem (a : ℕ) (T : HalfOpenLatticeBox 2) (y : ℤ) :
    T.finsetCells ⊆ (sourceLeg a T y).finsetCells := by
  intro u hu
  have hh := (T.mem_finsetCells_iff u).mp hu
  rw [HalfOpenLatticeBox.mem_finsetCells_iff]
  intro j
  fin_cases j
  · exact hh 0
  · change min (T.lower 1) y ≤ u 1 ∧ u 1 < max (T.upper 1) (y + a)
    exact ⟨(min_le_left _ _).trans (hh 1).1, (hh 1).2.trans_le (le_max_left _ _)⟩

theorem target_mem (a : ℕ) (T : HalfOpenLatticeBox 2) (q : Site 2) (y : ℤ) :
    (square a q).finsetCells ⊆ (piece a T q y 2).finsetCells := by
  intro u hu
  have hh := ((square a q).mem_finsetCells_iff u).mp hu
  rw [HalfOpenLatticeBox.mem_finsetCells_iff]
  intro j
  fin_cases j
  · exact hh 0
  · change min (q 1) y ≤ u 1 ∧ u 1 < max (q 1) y + a
    have hm := le_max_left (q 1) y
    have hl := (hh 1).1
    have hu := (hh 1).2
    change u 1 < q 1 + (a : ℤ) at hu
    exact ⟨(min_le_left _ _).trans hl, by omega⟩

theorem common_band (a : ℕ) (T : HalfOpenLatticeBox 2) (q : Site 2) (y : ℤ) :
    ∀ k, (piece a T q y k).lower 1 ≤ y ∧ y + a ≤ (piece a T q y k).upper 1 := by
  intro k
  fin_cases k
  · exact ⟨min_le_right _ _, le_max_right _ _⟩
  · exact ⟨le_rfl, le_rfl⟩
  · change min (q 1) y ≤ y ∧ y + a ≤ max (q 1) y + a
    have hm := le_max_right (q 1) y
    exact ⟨min_le_right _ _, by omega⟩

theorem pieces_fat (a : ℕ) (T : HalfOpenLatticeBox 2) (q : Site 2) (y : ℤ)
    (hT : ∀ j, (a : ℤ) ≤ T.upper j - T.lower j) :
    ∀ k j, (a : ℤ) ≤ (piece a T q y k).upper j - (piece a T q y k).lower j := by
  intro k j
  fin_cases k
  · fin_cases j
    · exact hT 0
    · change (a : ℤ) ≤ max (T.upper 1) (y + a) - min (T.lower 1) y
      have ht := hT 1
      have hh := le_max_left (T.upper 1) (y + a)
      have hl := min_le_left (T.lower 1) y
      omega
  · fin_cases j
    · change (a : ℤ) ≤ max (T.upper 0) (q 0 + a) - min (T.lower 0) (q 0)
      have ht := hT 0
      have hh := le_max_left (T.upper 0) (q 0 + a)
      have hl := min_le_left (T.lower 0) (q 0)
      omega
    · change (a : ℤ) ≤ y + a - y
      omega
  · exact CombPlacement.branch_fat a _ _ _ j

/-- Both actual legs meet the actual bridge on explicit lattice cells.
These are literal overlaps of positive width, not abstract graph edges. -/
theorem legs_meet_bridge (a : ℕ) (ha : 0 < a) (T : HalfOpenLatticeBox 2) (q : Site 2) (y : ℤ)
    (hT : (a : ℤ) ≤ T.upper 0 - T.lower 0) :
    ![T.lower 0, y] ∈ (piece a T q y 0).finsetCells ∩ (piece a T q y 1).finsetCells ∧
      ![q 0, y] ∈ (piece a T q y 2).finsetCells ∩ (piece a T q y 1).finsetCells := by
  have ha' : (0 : ℤ) < a := Int.natCast_pos.mpr ha
  constructor <;> apply Finset.mem_inter.mpr <;> constructor <;>
    rw [HalfOpenLatticeBox.mem_finsetCells_iff] <;> intro j <;> fin_cases j
  · change T.lower 0 ≤ T.lower 0 ∧ T.lower 0 < T.upper 0
    omega
  · change min (T.lower 1) y ≤ y ∧ y < max (T.upper 1) (y + a)
    have hm := le_max_right (T.upper 1) (y + a)
    exact ⟨min_le_right _ _, by omega⟩
  · change min (T.lower 0) (q 0) ≤ T.lower 0 ∧ T.lower 0 < max (T.upper 0) (q 0 + a)
    have hm := le_max_left (T.upper 0) (q 0 + a)
    exact ⟨min_le_left _ _, by omega⟩
  · change y ≤ y ∧ y < y + (a : ℤ)
    omega
  · change q 0 ≤ q 0 ∧ q 0 < q 0 + (a : ℤ)
    omega
  · change min (q 1) y ≤ y ∧ y < max (q 1) y + a
    have hm := le_max_right (q 1) y
    exact ⟨min_le_right _ _, by omega⟩
  · change min (T.lower 0) (q 0) ≤ q 0 ∧ q 0 < max (T.upper 0) (q 0 + a)
    have hm := le_max_right (T.upper 0) (q 0 + a)
    exact ⟨min_le_right _ _, by omega⟩
  · change y ≤ y ∧ y < y + (a : ℤ)
    omega

theorem pieces_separated {ι : Type} (I : Finset ι) (O : ι → HalfOpenLatticeBox 2)
    (a g : ℕ) (T : HalfOpenLatticeBox 2) (q : Site 2) (y : ℤ)
    (hSource : ∀ i ∈ I, T.upper 0 + (g : ℤ) ≤ (O i).lower 0 ∨
      (O i).upper 0 + (g : ℤ) ≤ T.lower 0)
    (hTarget : ∀ i ∈ I, corridorClear a g (O i) 0 (q 0))
    (hBridge : ∀ i ∈ I, corridorClear a g (O i) 1 y) :
    ∀ k i, i ∈ I → (piece a T q y k).SeparatedBy (O i) g := by
  intro k i hi
  fin_cases k
  · exact ⟨0, hSource i hi⟩
  · exact ⟨1, hBridge i hi⟩
  · exact CombPlacement.branch_separated _ _ _ _ (hTarget i hi)

theorem pieces_inside (a : ℕ) (T B : HalfOpenLatticeBox 2) (q : Site 2) (y : ℤ)
    (hT : T.IsNestedIn B)
    (hQ : ∀ j, B.lower j ≤ q j ∧ q j + (a : ℤ) ≤ B.upper j)
    (hy : B.lower 1 ≤ y ∧ y + (a : ℤ) ≤ B.upper 1) :
    ∀ k j, B.lower j ≤ (piece a T q y k).lower j ∧
      (piece a T q y k).upper j ≤ B.upper j := by
  intro k j
  fin_cases k
  · fin_cases j
    · exact ⟨(hT 0).1, (hT 0).2.2⟩
    · change B.lower 1 ≤ min (T.lower 1) y ∧ max (T.upper 1) (y + a) ≤ B.upper 1
      exact ⟨le_min (hT 1).1 hy.1, max_le (hT 1).2.2 hy.2⟩
  · fin_cases j
    · change B.lower 0 ≤ min (T.lower 0) (q 0) ∧ max (T.upper 0) (q 0 + a) ≤ B.upper 0
      exact ⟨le_min (hT 0).1 (hQ 0).1, max_le (hT 0).2.2 (hQ 0).2⟩
    · exact hy
  · fin_cases j
    · exact hQ 0
    · change B.lower 1 ≤ min (q 1) y ∧ max (q 1) y + a ≤ B.upper 1
      refine ⟨le_min (hQ 1).1 hy.1, ?_⟩
      rw [← max_add_add_right]
      exact max_le (hQ 1).2 hy.2

/-- A literal terminal escape is chosen within a bounded normal search
radius, including at an ambient boundary. The same obstacle gap is kept
on all three actual pieces. Only the source/target projection corridors
are input; the bridge is constructed by finite interval avoidance. -/
theorem exists_escape {ι : Type} (I : Finset ι) (O : ι → HalfOpenLatticeBox 2)
    (P M width a g : ℕ) (hM : 0 < M) (hCard : I.card ≤ P)
    (hWidth : ∀ i ∈ I, (O i).upper 1 - (O i).lower 1 ≤ (width : ℤ))
    (T B : HalfOpenLatticeBox 2) (q : Site 2)
    (hT : T.IsNestedIn B) (hFat : ∀ j, (a : ℤ) ≤ T.upper j - T.lower j)
    (hQ : ∀ j, B.lower j ≤ q j ∧ q j + (a : ℤ) ≤ B.upper j)
    (hRoom : 2 * reach P M width a g + a ≤ B.upper 1 - B.lower 1)
    (hSource : ∀ i ∈ I, T.upper 0 + (g : ℤ) ≤ (O i).lower 0 ∨
      (O i).upper 0 + (g : ℤ) ≤ T.lower 0)
    (hTarget : ∀ i ∈ I, corridorClear a g (O i) 0 (q 0)) :
    ∃ y : ℤ, |y - T.lower 1| ≤ reach P M width a g ∧
      Int.ModEq (M : ℤ) y (T.lower 1) ∧
      (∀ k j, B.lower j ≤ (piece a T q y k).lower j ∧ (piece a T q y k).upper j ≤ B.upper j) ∧
      (∀ k j, (a : ℤ) ≤ (piece a T q y k).upper j - (piece a T q y k).lower j) ∧
      (∀ k i, i ∈ I → (piece a T q y k).SeparatedBy (O i) g) ∧
      T.finsetCells ⊆ (piece a T q y 0).finsetCells ∧
      (square a q).finsetCells ⊆ (piece a T q y 2).finsetCells ∧
      ∀ k, (piece a T q y k).lower 1 ≤ y ∧ y + a ≤ (piece a T q y k).upper 1 := by
  have hAnchor : B.lower 1 ≤ T.lower 1 ∧ T.lower 1 ≤ B.upper 1 - (a : ℤ) := by
    have hn := hT 1
    have hf := hFat 1
    omega
  have hRoom' : 2 * reach P M width a g ≤ (B.upper 1 - (a : ℤ)) - B.lower 1 := by omega
  obtain ⟨y, hyl, hyu, hNear, hMod, hClear⟩ := exists_corridor_near I O P M width a g hM 1
    hCard hWidth (B.lower 1) (B.upper 1 - a) (T.lower 1) hAnchor hRoom'
  refine ⟨y, hNear, hMod, pieces_inside a T B q y hT hQ ⟨hyl, by omega⟩,
    pieces_fat a T q y hFat, pieces_separated I O a g T q y hSource hTarget hClear,
    source_mem a T y, target_mem a T q y, common_band a T q y⟩

/-- The whole local connector lies in a bounded enlargement of the
literal terminal room. This bound is fixed before channel clearance. -/
theorem pieces_local_bound (a : ℕ) (T : HalfOpenLatticeBox 2) (q : Site 2) (y D R : ℤ)
    (hD : 0 ≤ D) (hR : 0 ≤ R)
    (hT : ∀ j, (a : ℤ) ≤ T.upper j - T.lower j)
    (hQ : ∀ j, |q j - T.lower j| ≤ D) (hy : |y - T.lower 1| ≤ R) :
    ∀ k j, T.lower j - (D + R) ≤ (piece a T q y k).lower j ∧
      (piece a T q y k).upper j ≤ T.upper j + (D + R) := by
  intro k j
  have hq0 := abs_le.mp (hQ 0)
  have hq1 := abs_le.mp (hQ 1)
  have hy' := abs_le.mp hy
  have ht0 := hT 0
  have ht1 := hT 1
  fin_cases k <;> fin_cases j
  · change T.lower 0 - (D + R) ≤ T.lower 0 ∧ T.upper 0 ≤ T.upper 0 + (D + R)
    omega
  · change T.lower 1 - (D + R) ≤ min (T.lower 1) y ∧
      max (T.upper 1) (y + a) ≤ T.upper 1 + (D + R)
    exact ⟨le_min (by omega) (by omega), max_le (by omega) (by omega)⟩
  · change T.lower 0 - (D + R) ≤ min (T.lower 0) (q 0) ∧
      max (T.upper 0) (q 0 + a) ≤ T.upper 0 + (D + R)
    exact ⟨le_min (by omega) (by omega), max_le (by omega) (by omega)⟩
  · change T.lower 1 - (D + R) ≤ y ∧ y + a ≤ T.upper 1 + (D + R)
    omega
  · change T.lower 0 - (D + R) ≤ q 0 ∧ q 0 + a ≤ T.upper 0 + (D + R)
    omega
  · change T.lower 1 - (D + R) ≤ min (q 1) y ∧
      max (q 1) y + a ≤ T.upper 1 + (D + R)
    refine ⟨le_min (by omega) (by omega), ?_⟩
    rw [← max_add_add_right]
    exact max_le (by omega) (by omega)

/-- Large physical source clearance protects every actual local piece,
including from arbitrarily long channel carriers. -/
theorem separated_of_local_bound {d : ℕ} (T A O : HalfOpenLatticeBox d) (radius gap : ℤ)
    (hBound : ∀ j, T.lower j - radius ≤ A.lower j ∧ A.upper j ≤ T.upper j + radius)
    (hSep : T.SeparatedBy O (radius + gap)) : A.SeparatedBy O gap := by
  obtain ⟨j, hj | hj⟩ := hSep
  · exact ⟨j, Or.inl (by have := (hBound j).2; omega)⟩
  · exact ⟨j, Or.inr (by have := (hBound j).1; omega)⟩

theorem local_pieces_pair_separated {d : ℕ} (T U A B : HalfOpenLatticeBox d) (radius gap : ℤ)
    (hA : ∀ j, T.lower j - radius ≤ A.lower j ∧ A.upper j ≤ T.upper j + radius)
    (hB : ∀ j, U.lower j - radius ≤ B.lower j ∧ B.upper j ≤ U.upper j + radius)
    (hSep : T.SeparatedBy U (2 * radius + gap)) : A.SeparatedBy B gap := by
  obtain ⟨j, hj | hj⟩ := hSep
  · exact ⟨j, Or.inl (by have := (hA j).2; have := (hB j).1; omega)⟩
  · exact ⟨j, Or.inr (by have := (hB j).2; have := (hA j).1; omega)⟩

theorem tail_pieces_local_bound (a : ℕ) (T : HalfOpenLatticeBox 2) (q : Site 2) (y D R start : ℤ)
    (height : ℕ) (hD : 0 ≤ D) (hR : 0 ≤ R)
    (hT : ∀ j, (a : ℤ) ≤ T.upper j - T.lower j)
    (hQ : ∀ j, |q j - T.lower j| ≤ D) (hy : |y - T.lower 1| ≤ R) :
    ∀ k j, (tailPrismBox start height T).lower j - (D + R) ≤
        (tailPrismBox start height (piece a T q y k)).lower j ∧
      (tailPrismBox start height (piece a T q y k)).upper j ≤
        (tailPrismBox start height T).upper j + (D + R) := by
  intro k j
  refine Fin.cases ?_ (fun j => ?_) j
  · change start - (D + R) ≤ start ∧ start + (height : ℤ) ≤ start + height + (D + R)
    omega
  · exact pieces_local_bound a T q y D R hD hR hT hQ hy k j

/-- A bounded escape neighborhood cannot meet opposite outer faces.
Boundary contact is allowed on any nearby face. -/
theorem no_opposite_faces (T A B : HalfOpenLatticeBox 2) (radius : ℤ)
    (hBound : ∀ j, T.lower j - radius ≤ A.lower j ∧ A.upper j ≤ T.upper j + radius)
    (hRoom : ∀ j, T.upper j - T.lower j + 2 * radius < B.upper j - B.lower j) :
    ∀ j, ¬(A.lower j = B.lower j ∧ A.upper j = B.upper j) := by
  intro j h
  have hb := hBound j
  have hr := hRoom j
  omega

private theorem modEq_min (M x y base : ℤ) (hx : Int.ModEq M x base) (hy : Int.ModEq M y base) :
    Int.ModEq M (min x y) base := by
  rcases le_total x y with h | h
  · simpa only [min_eq_left h] using hx
  · simpa only [min_eq_right h] using hy

private theorem modEq_max (M x y base : ℤ) (hx : Int.ModEq M x base) (hy : Int.ModEq M y base) :
    Int.ModEq M (max x y) base := by
  rcases le_total x y with h | h
  · simpa only [max_eq_right h] using hy
  · simpa only [max_eq_left h] using hx

theorem pieces_phase (M a : ℕ) (T : HalfOpenLatticeBox 2) (q base : Site 2) (y : ℤ)
    (ha : (M : ℤ) ∣ a)
    (hT : ∀ j, Int.ModEq (M : ℤ) (T.lower j) (base j) ∧ Int.ModEq (M : ℤ) (T.upper j) (base j))
    (hQ : ∀ j, Int.ModEq (M : ℤ) (q j) (base j)) (hy : Int.ModEq (M : ℤ) y (base 1)) :
    ∀ k j, Int.ModEq (M : ℤ) ((piece a T q y k).lower j) (base j) ∧
      Int.ModEq (M : ℤ) ((piece a T q y k).upper j) (base j) := by
  have ha0 : Int.ModEq (M : ℤ) (a : ℤ) 0 := Int.modEq_zero_iff_dvd.mpr ha
  have hyA : Int.ModEq (M : ℤ) (y + a) (base 1) := by simpa only [add_zero] using hy.add ha0
  have hQA (j : Fin 2) : Int.ModEq (M : ℤ) (q j + a) (base j) := by
    simpa only [add_zero] using (hQ j).add ha0
  intro k j
  fin_cases k <;> fin_cases j
  · exact hT 0
  · exact ⟨modEq_min _ _ _ _ (hT 1).1 hy, modEq_max _ _ _ _ (hT 1).2 hyA⟩
  · exact ⟨modEq_min _ _ _ _ (hT 0).1 (hQ 0), modEq_max _ _ _ _ (hT 0).2 (hQA 0)⟩
  · exact ⟨hy, hyA⟩
  · exact ⟨hQ 0, hQA 0⟩
  · refine ⟨modEq_min _ _ _ _ (hQ 1) hy, ?_⟩
    exact (by simpa only [add_zero] using (modEq_max _ _ _ _ (hQ 1) hy).add ha0)

theorem pieces_side_divisible (M a : ℕ) (T : HalfOpenLatticeBox 2) (q : Site 2) (y : ℤ)
    (ha : (M : ℤ) ∣ a) (hT : ∀ j, (M : ℤ) ∣ T.upper j - T.lower j)
    (hQ : ∀ j, Int.ModEq (M : ℤ) (q j) (T.lower j)) (hy : Int.ModEq (M : ℤ) y (T.lower 1)) :
    ∀ k j, (M : ℤ) ∣ (piece a T q y k).upper j - (piece a T q y k).lower j := by
  intro k j
  have hh := pieces_phase M a T q T.lower y ha
    (fun j => ⟨Int.ModEq.refl _, (Int.modEq_iff_dvd.mpr (hT j)).symm⟩) hQ hy k j
  exact Int.modEq_iff_dvd.mp (hh.1.trans hh.2.symm)

end ContinuousRectangleTilings.TerminalEscapes
