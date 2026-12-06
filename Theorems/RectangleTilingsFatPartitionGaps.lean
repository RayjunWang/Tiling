import Theorems.RectangleTilingsArrayTrackRowCharges

/-! Fat rectangular partitions give exact normal clearance at every port. -/

set_option autoImplicit false
set_option maxHeartbeats 2100000
noncomputable section

namespace ContinuousRectangleTilings.HalfOpenLatticeBox

/-- If a whole rectangular partition has positive minimum width, each
part meets an outside face or has at least that width of clearance. -/
theorem boundaryGaps_of_fat_partition {d : ℕ} {ι : Type*}
    (B : HalfOpenLatticeBox d) (I : Finset ι) (C : ι → HalfOpenLatticeBox d) (g : ℤ)
    (hg : 0 < g) (hWide : ∀ p ∈ I, ∀ j, g ≤ (C p).upper j - (C p).lower j)
    (hNest : ∀ p ∈ I, (C p).IsNestedIn B)
    (hApart : (I : Set ι).PairwiseDisjoint fun p => (C p).finsetCells)
    (hCover : I.biUnion (fun p => (C p).finsetCells) = B.finsetCells)
    (p : ι) (hp : p ∈ I) (axis : Fin d) :
    ((C p).lower axis = B.lower axis ∨ g ≤ (C p).lower axis - B.lower axis) ∧
      ((C p).upper axis = B.upper axis ∨ g ≤ B.upper axis - (C p).upper axis) := by
  have hP (j : Fin d) : (C p).lower j < (C p).upper j := by have h := hWide p hp j; omega
  have hAnchor : (C p).lower ∈ (C p).finsetCells :=
    ((C p).mem_finsetCells_iff _).mpr (fun j => ⟨le_rfl, hP j⟩)
  have hLast : Function.update (C p).lower axis ((C p).upper axis - 1) ∈ (C p).finsetCells := by
    apply ((C p).mem_finsetCells_iff _).mpr
    intro j
    by_cases hj : j = axis
    · subst j
      rw [Function.update_self]
      have ht := hP axis
      omega
    · rw [Function.update_of_ne hj]
      exact ⟨le_rfl, hP j⟩
  constructor
  · by_cases h : (C p).lower axis = B.lower axis
    · exact Or.inl h
    · right
      let x := Function.update (C p).lower axis ((C p).lower axis - 1)
      have hx : x ∈ B.finsetCells := by
        apply (B.mem_finsetCells_iff _).mpr
        intro j
        have hN := hNest p hp j
        by_cases hj : j = axis
        · subst j
          dsimp only [x]
          rw [Function.update_self]
          have ht := hP axis
          omega
        · simpa [x, Function.update_of_ne hj] using And.intro hN.1 ((hP j).trans_le hN.2.2)
      rw [← hCover] at hx
      obtain ⟨q, hq, hx⟩ := Finset.mem_biUnion.mp hx
      have hx' := ((C q).mem_finsetCells_iff _).mp hx
      have hqNe : p ≠ q := by
        intro he
        subst q
        have hh := (hx' axis).1
        simp [x] at hh
      have hEnd : (C q).upper axis ≤ (C p).lower axis := by
        by_contra! hEnd
        apply Finset.disjoint_left.mp (hApart hp hq hqNe) hAnchor
        apply ((C q).mem_finsetCells_iff _).mpr
        intro j
        have hX := hx' j
        by_cases hj : j = axis
        · subst j
          simp only [x, Function.update_self] at hX
          exact ⟨by omega, hEnd⟩
        · simpa only [x, Function.update_of_ne hj] using hX
      have hqW := hWide q hq axis
      have hqL := (hNest q hq axis).1
      omega
  · by_cases h : (C p).upper axis = B.upper axis
    · exact Or.inl h
    · right
      let x := Function.update (C p).lower axis ((C p).upper axis)
      have hx : x ∈ B.finsetCells := by
        apply (B.mem_finsetCells_iff _).mpr
        intro j
        have hN := hNest p hp j
        by_cases hj : j = axis
        · subst j
          dsimp only [x]
          rw [Function.update_self]
          exact ⟨hN.1.trans hN.2.1, lt_of_le_of_ne hN.2.2 h⟩
        · simpa [x, Function.update_of_ne hj] using And.intro hN.1 ((hP j).trans_le hN.2.2)
      rw [← hCover] at hx
      obtain ⟨q, hq, hx⟩ := Finset.mem_biUnion.mp hx
      have hx' := ((C q).mem_finsetCells_iff _).mp hx
      have hqNe : p ≠ q := by
        intro he
        subst q
        have hh := (hx' axis).2
        simp [x] at hh
      have hBegin : (C p).upper axis ≤ (C q).lower axis := by
        by_contra! hBegin
        apply Finset.disjoint_left.mp (hApart hp hq hqNe) hLast
        apply ((C q).mem_finsetCells_iff _).mpr
        intro j
        by_cases hj : j = axis
        · subst j
          rw [Function.update_self]
          have hX := (hx' axis).2
          simp only [x, Function.update_self] at hX
          omega
        · rw [Function.update_of_ne hj]
          simpa only [x, Function.update_of_ne hj] using hx' j
      have hqW := hWide q hq axis
      have hqU := (hNest q hq axis).2.2
      omega

end ContinuousRectangleTilings.HalfOpenLatticeBox

