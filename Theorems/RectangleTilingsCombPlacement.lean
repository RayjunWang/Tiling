import Theorems.RectangleTilingsSparseDetours

/-!
# Bounded placement of a comb away from bounded projected obstacles

The vertical columns are selected near the supplied terminal coordinates.
Their potentially long vertical extent does not enter the search radius.
The common horizontal spine is chosen by the same finite interval argument.
This module does not replace the separate local terminal escape geometry.
-/

set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section

namespace ContinuousRectangleTilings.CombPlacement

open SparseDetours

def branch (a : ℕ) (x terminalY spineY : ℤ) : HalfOpenLatticeBox 2 :=
  ⟨![x, min terminalY spineY], ![x + (a : ℤ), max terminalY spineY + (a : ℤ)]⟩

def spine (a : ℕ) (left right spineY : ℤ) : HalfOpenLatticeBox 2 :=
  ⟨![left, spineY], ![right + (a : ℤ), spineY + (a : ℤ)]⟩

theorem branch_fat (a : ℕ) (x terminalY spineY : ℤ) :
    ∀ j, (a : ℤ) ≤ (branch a x terminalY spineY).upper j -
      (branch a x terminalY spineY).lower j := by
  intro j
  fin_cases j
  · change (a : ℤ) ≤ x + a - x
    omega
  · change (a : ℤ) ≤ max terminalY spineY + a - min terminalY spineY
    have := min_le_left terminalY spineY
    have := le_max_left terminalY spineY
    omega

theorem spine_fat (a : ℕ) (left right spineY : ℤ) (h : left ≤ right) :
    ∀ j, (a : ℤ) ≤ (spine a left right spineY).upper j -
      (spine a left right spineY).lower j := by
  intro j
  fin_cases j
  · change (a : ℤ) ≤ right + a - left
    omega
  · change (a : ℤ) ≤ spineY + a - spineY
    omega

theorem branch_separated {a g : ℕ} (O : HalfOpenLatticeBox 2)
    (x terminalY spineY : ℤ) (h : corridorClear a g O 0 x) :
    (branch a x terminalY spineY).SeparatedBy O g := by
  refine ⟨0, ?_⟩
  simpa only [branch, Matrix.cons_val_zero] using h

theorem spine_separated {a g : ℕ} (O : HalfOpenLatticeBox 2)
    (left right spineY : ℤ) (h : corridorClear a g O 1 spineY) :
    (spine a left right spineY).SeparatedBy O g := by
  refine ⟨1, ?_⟩
  simpa only [spine, Matrix.cons_val_one, Matrix.cons_val_zero] using h

theorem branch_boundaryMargin {a g : ℕ} (B : HalfOpenLatticeBox 2)
    (x terminalY spineY : ℤ)
    (hx : B.lower 0 + (g : ℤ) ≤ x ∧ x + (a : ℤ) + g ≤ B.upper 0)
    (ht : B.lower 1 + (g : ℤ) ≤ terminalY ∧ terminalY + (a : ℤ) + g ≤ B.upper 1)
    (hy : B.lower 1 + (g : ℤ) ≤ spineY ∧ spineY + (a : ℤ) + g ≤ B.upper 1) :
    ∀ j, B.lower j + (g : ℤ) ≤ (branch a x terminalY spineY).lower j ∧
      (branch a x terminalY spineY).upper j + (g : ℤ) ≤ B.upper j := by
  intro j
  fin_cases j
  · exact hx
  · change B.lower 1 + (g : ℤ) ≤ min terminalY spineY ∧
      max terminalY spineY + (a : ℤ) + g ≤ B.upper 1
    refine ⟨le_min ht.1 hy.1, ?_⟩
    rcases le_total terminalY spineY with h | h
    · rw [max_eq_right h]
      exact hy.2
    · rw [max_eq_left h]
      exact ht.2

theorem spine_boundaryMargin {a g : ℕ} (B : HalfOpenLatticeBox 2)
    (left right spineY : ℤ)
    (hl : B.lower 0 + (g : ℤ) ≤ left)
    (hr : right + (a : ℤ) + g ≤ B.upper 0)
    (hy : B.lower 1 + (g : ℤ) ≤ spineY ∧ spineY + (a : ℤ) + g ≤ B.upper 1) :
    ∀ j, B.lower j + (g : ℤ) ≤ (spine a left right spineY).lower j ∧
      (spine a left right spineY).upper j + (g : ℤ) ≤ B.upper j := by
  intro j
  fin_cases j
  · exact ⟨hl, hr⟩
  · exact hy

theorem branch_meets_spine (a : ℕ) (ha : 0 < a) (left right x terminalY spineY : ℤ)
    (hx : left ≤ x ∧ x ≤ right) :
    ![x, spineY] ∈ (branch a x terminalY spineY).finsetCells ∩
      (spine a left right spineY).finsetCells := by
  have ha' : (0 : ℤ) < a := Int.natCast_pos.mpr ha
  apply Finset.mem_inter.mpr
  constructor <;> rw [HalfOpenLatticeBox.mem_finsetCells_iff] <;> intro j <;> fin_cases j
  · change x ≤ x ∧ x < x + (a : ℤ)
    omega
  · change min terminalY spineY ≤ spineY ∧ spineY < max terminalY spineY + (a : ℤ)
    have hm := le_max_right terminalY spineY
    exact ⟨min_le_right _ _, by omega⟩
  · change left ≤ x ∧ x < right + (a : ℤ)
    omega
  · change spineY ≤ spineY ∧ spineY < spineY + (a : ℤ)
    omega

/-- One actual spine and any finite number of actual branches can be
placed away from every bounded projected obstacle. The displacement
bound depends on the number and transverse width of obstacles, not on
the branch lengths. No mutual separation between the branches is needed. -/
theorem exists_comb_near {ι κ : Type} (I : Finset ι) (O : ι → HalfOpenLatticeBox 2)
    (J : Finset κ) (terminal : κ → Site 2) (B : HalfOpenLatticeBox 2)
    (P M width a g : ℕ) (hM : 0 < M) (ha : 0 < a) (hCard : I.card ≤ P)
    (hObstacle : ∀ i ∈ I, ∀ j, (O i).upper j - (O i).lower j ≤ (width : ℤ))
    (hTerminal : ∀ j ∈ J, BoundaryMargin a g B (terminal j))
    (spineAnchor : ℤ)
    (hSpineAnchor : B.lower 1 + (g : ℤ) ≤ spineAnchor ∧
      spineAnchor + (a : ℤ) + g ≤ B.upper 1)
    (hRoom : ∀ j, 2 * reach P M width a g ≤ B.upper j - B.lower j - (a : ℤ) - 2 * g) :
    ∃ (spineY : ℤ) (columnX : κ → ℤ),
      |spineY - spineAnchor| ≤ reach P M width a g ∧
      Int.ModEq (M : ℤ) spineY spineAnchor ∧
      (∀ j ∈ J, |columnX j - terminal j 0| ≤ reach P M width a g ∧
        Int.ModEq (M : ℤ) (columnX j) (terminal j 0)) ∧
      (∀ i ∈ I, (spine a (B.lower 0 + g) (B.upper 0 - a - g) spineY).SeparatedBy (O i) g) ∧
      (∀ j ∈ J, ∀ i ∈ I, (branch a (columnX j) (terminal j 1) spineY).SeparatedBy (O i) g) ∧
      (∀ k, B.lower k + (g : ℤ) ≤ (spine a (B.lower 0 + g) (B.upper 0 - a - g) spineY).lower k ∧
        (spine a (B.lower 0 + g) (B.upper 0 - a - g) spineY).upper k + (g : ℤ) ≤ B.upper k) ∧
      (∀ j ∈ J, ∀ k, B.lower k + (g : ℤ) ≤ (branch a (columnX j) (terminal j 1) spineY).lower k ∧
        (branch a (columnX j) (terminal j 1) spineY).upper k + (g : ℤ) ≤ B.upper k) ∧
      ∀ j ∈ J, ![columnX j, spineY] ∈
        (branch a (columnX j) (terminal j 1) spineY).finsetCells ∩
        (spine a (B.lower 0 + g) (B.upper 0 - a - g) spineY).finsetCells := by
  classical
  have hSpineRange : B.lower 1 + (g : ℤ) ≤ spineAnchor ∧
      spineAnchor ≤ B.upper 1 - (a : ℤ) - g := by omega
  have hSpineRoom : 2 * reach P M width a g ≤
      (B.upper 1 - (a : ℤ) - g) - (B.lower 1 + g) := by have := hRoom 1; omega
  obtain ⟨y, hyl, hyu, hyNear, hyMod, hyClear⟩ := exists_corridor_near I O P M width a g hM 1 hCard
    (fun i hi => hObstacle i hi 1) (B.lower 1 + g) (B.upper 1 - a - g)
    spineAnchor hSpineRange hSpineRoom
  have hy : B.lower 1 + (g : ℤ) ≤ y ∧ y + (a : ℤ) + g ≤ B.upper 1 := by omega
  have hColumn : ∀ j ∈ J, ∃ x : ℤ,
      B.lower 0 + (g : ℤ) ≤ x ∧ x ≤ B.upper 0 - (a : ℤ) - g ∧
      |x - terminal j 0| ≤ reach P M width a g ∧
      Int.ModEq (M : ℤ) x (terminal j 0) ∧ ∀ i ∈ I, corridorClear a g (O i) 0 x := by
    intro j hj
    have ht := hTerminal j hj 0
    apply exists_corridor_near I O P M width a g hM 0 hCard
      (fun i hi => hObstacle i hi 0) (B.lower 0 + g) (B.upper 0 - a - g) (terminal j 0)
    · omega
    · have := hRoom 0
      omega
  choose x hx using hColumn
  let X (j : κ) := if hj : j ∈ J then x j hj else B.lower 0 + g
  have hX (j : κ) (hj : j ∈ J) : X j = x j hj := dif_pos hj
  refine ⟨y, X, hyNear, hyMod, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro j hj
    rw [hX j hj]
    exact ⟨(hx j hj).2.2.1, (hx j hj).2.2.2.1⟩
  · intro i hi
    exact spine_separated (O i) _ _ _ (hyClear i hi)
  · intro j hj i hi
    rw [hX j hj]
    exact branch_separated (O i) _ _ _ ((hx j hj).2.2.2.2 i hi)
  · exact spine_boundaryMargin B _ _ _ le_rfl (by omega) hy
  · intro j hj
    rw [hX j hj]
    exact branch_boundaryMargin B _ _ _ ⟨(hx j hj).1, by have := (hx j hj).2.1; omega⟩
      (hTerminal j hj 1) hy
  · intro j hj
    rw [hX j hj]
    exact branch_meets_spine a ha _ _ _ _ _ ⟨(hx j hj).1, (hx j hj).2.1⟩

end ContinuousRectangleTilings.CombPlacement
