import Theorems.RectangleTilingsFinitePhysicalWindowOutlet

/-! A fixed old receiver and a later deep receiver keep their literal shared cut. -/

set_option autoImplicit false
set_option maxHeartbeats 3500000
noncomputable section

namespace ContinuousRectangleTilings

def receiverExtensionEnclosure (old later : HalfOpenLatticeBox 3) (axis : Fin 3) : HalfOpenLatticeBox 3 :=
  later.axisSlab axis (min (old.lower axis) (later.lower axis)) (max (old.upper axis) (later.upper axis))

theorem receiverExtensionEnclosure_geometry (old later : HalfOpenLatticeBox 3) (axis : Fin 3)
    (reflected : Bool) (hOld : ∀ j, old.lower j ≤ old.upper j)
    (hLater : ∀ j, later.lower j ≤ later.upper j)
    (hMeet : if reflected then later.upper axis = old.lower axis else old.upper axis = later.lower axis)
    (hTangent : ∀ j ≠ axis, later.lower j ≤ old.lower j ∧ old.upper j ≤ later.upper j) :
    old.IsNestedIn (receiverExtensionEnclosure old later axis) ∧
      later.IsNestedIn (receiverExtensionEnclosure old later axis) ∧
      (if reflected then later.lower axis = (receiverExtensionEnclosure old later axis).lower axis
        else later.upper axis = (receiverExtensionEnclosure old later axis).upper axis) := by
  have hOldIn : old.IsNestedIn (receiverExtensionEnclosure old later axis) := by
    intro j
    by_cases hj : j = axis
    · subst j
      simpa only [receiverExtensionEnclosure, HalfOpenLatticeBox.axisSlab, Function.update_self]
        using And.intro (min_le_left (old.lower axis) (later.lower axis))
          ⟨hOld axis, le_max_left (old.upper axis) (later.upper axis)⟩
    · simpa only [receiverExtensionEnclosure, HalfOpenLatticeBox.axisSlab, Function.update_of_ne hj]
        using And.intro (hTangent j hj).1 ⟨hOld j, (hTangent j hj).2⟩
  have hLaterIn : later.IsNestedIn (receiverExtensionEnclosure old later axis) := by
    intro j
    by_cases hj : j = axis
    · subst j
      simpa only [receiverExtensionEnclosure, HalfOpenLatticeBox.axisSlab, Function.update_self]
        using And.intro (min_le_right (old.lower axis) (later.lower axis))
          ⟨hLater axis, le_max_right (old.upper axis) (later.upper axis)⟩
    · simpa only [receiverExtensionEnclosure, HalfOpenLatticeBox.axisSlab, Function.update_of_ne hj]
        using And.intro (le_refl (later.lower j)) ⟨hLater j, le_refl (later.upper j)⟩
  refine ⟨hOldIn, hLaterIn, ?_⟩
  cases reflected <;> simp only [Bool.false_eq_true, if_false, if_true] at hMeet ⊢
  · simp only [receiverExtensionEnclosure, HalfOpenLatticeBox.axisSlab, Function.update_self]
    exact (max_eq_right (hMeet.trans_le (hLater axis))).symm
  · simp only [receiverExtensionEnclosure, HalfOpenLatticeBox.axisSlab, Function.update_self]
    exact (min_eq_right ((hLater axis).trans_eq hMeet)).symm

/-- The old cell has fixed fatness. The later cell may widen and deepen
after all global counts; their interface stays at the original endpoint. -/
theorem exists_twoCellReceiverChart (fat : ℕ) (hFat : 0 < fat)
    (old later : HalfOpenLatticeBox 3) (axis : Fin 3) (reflected : Bool)
    (hOld : ∀ j, (fat : ℤ) ≤ old.upper j - old.lower j)
    (hLater : ∀ j, (fat : ℤ) ≤ later.upper j - later.lower j)
    (hMeet : if reflected then later.upper axis = old.lower axis else old.upper axis = later.lower axis)
    (hTangent : ∀ j ≠ axis, later.lower j ≤ old.lower j ∧ old.upper j ≤ later.upper j) :
    ∃ A : ExteriorFatChart fat (old.finsetCells ∪ later.finsetCells),
      ∃ oldMark laterMark : Fin A.count,
        A.count = 2 ∧ oldMark ≠ laterMark ∧ A.cell oldMark = old ∧ A.cell laterMark = later ∧
        (∀ j, j ≠ axis ∨ reflected = false → A.closedFace oldMark j false) ∧
        (∀ j, j ≠ axis ∨ reflected = true → A.closedFace oldMark j true) := by
  classical
  have hf : (0 : ℤ) < fat := Int.natCast_pos.mpr hFat
  have hOldPos (j) : old.lower j < old.upper j := by have hh := hOld j; omega
  have hLaterPos (j) : later.lower j < later.upper j := by have hh := hLater j; omega
  have hDisjoint : Disjoint old.cells later.cells := by
    apply Set.disjoint_left.mpr
    intro u ho hl
    have ho := ho axis
    have hl := hl axis
    cases reflected <;> simp only [Bool.false_eq_true, if_false, if_true] at hMeet <;> omega
  have hAdj : FatRectangularFaceAdjacent fat old later := by
    refine ⟨axis, ?_, ?_⟩
    · cases reflected
      · exact Or.inl hMeet
      · exact Or.inr hMeet
    · intro j hj
      rw [min_eq_left (hTangent j hj).2, max_eq_left (hTangent j hj).1]
      exact hOld j
  let cell : Fin 2 → HalfOpenLatticeBox 3 := fun v => if v = 0 then old else later
  have hCover : (Finset.univ.biUnion fun v => (cell v).finsetCells) = old.finsetCells ∪ later.finsetCells := by
    ext u
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_union]
    constructor
    · rintro ⟨v, hv⟩
      fin_cases v
      · exact Or.inl hv
      · exact Or.inr hv
    · rintro (hu | hu)
      · exact ⟨0, hu⟩
      · exact ⟨1, hu⟩
  have hCellDisjoint : Pairwise fun v w => Disjoint (cell v).cells (cell w).cells := by
    intro v w hvw
    fin_cases v <;> fin_cases w
    · exact (hvw rfl).elim
    · exact hDisjoint
    · exact hDisjoint.symm
    · exact (hvw rfl).elim
  have hCellFat (v : Fin 2) (j) : (fat : ℤ) ≤ (cell v).upper j - (cell v).lower j := by
    fin_cases v
    · exact hOld j
    · exact hLater j
  have hPaths (v : Fin 2) : Relation.ReflTransGen
      (fun u v => FatRectangularFaceAdjacent fat (cell u) (cell v)) 0 v := by
    fin_cases v
    · exact .refl
    · exact Relation.ReflTransGen.single hAdj
  let A : ExteriorFatChart fat (old.finsetCells ∪ later.finsetCells) :=
    ⟨2, cell, 0, hCover, hCellDisjoint, hCellFat, hPaths⟩
  refine ⟨A, 0, 1, rfl, by change (0 : Fin 2) ≠ 1; decide, rfl, rfl, ?_, ?_⟩
  · intro j hj w _
    change old.lower j ≠ (cell w).upper j
    intro he
    fin_cases w
    · have hh := hOldPos j
      change old.lower j = old.upper j at he
      omega
    · change old.lower j = later.upper j at he
      by_cases hja : j = axis
      · subst j
        have hr : reflected = false := hj.resolve_left (by simp)
        rw [hr] at hMeet
        have ho := hOldPos axis
        have hl := hLaterPos axis
        simp only [Bool.false_eq_true, if_false] at hMeet
        omega
      · have ht := hTangent j hja
        have ho := hOldPos j
        omega
  · intro j hj w _
    change old.upper j ≠ (cell w).lower j
    intro he
    fin_cases w
    · have hh := hOldPos j
      change old.upper j = old.lower j at he
      omega
    · change old.upper j = later.lower j at he
      by_cases hja : j = axis
      · subst j
        have hr : reflected = true := hj.resolve_left (by simp)
        rw [hr] at hMeet
        have ho := hOldPos axis
        have hl := hLaterPos axis
        simp only [if_true] at hMeet
        omega
      · have ht := hTangent j hja
        have ho := hOldPos j
        omega

end ContinuousRectangleTilings
