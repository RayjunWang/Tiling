import Theorems.RectangleTilingsSharedWindowSingleMoveGeometry

/-! Derive the free endpoint owner seeds from the actual original source
footprint on a common active normal slice. Full-height chart seeds are
independent of the endpoint's literal movie time. -/

set_option autoImplicit false
set_option maxHeartbeats 2400000
noncomputable section

namespace ContinuousRectangleTilings

open scoped Classical

theorem phaseLateral_source_lower_free {ι : Type}
    (A source : HalfOpenLatticeBox 3) (I : Finset ι) (obstacle : ι → HalfOpenLatticeBox 3)
    (axis : Fin 3) (f : Fin 2 ≃ Fin 2) (z : ℤ)
    (hNest : source.IsNestedIn A)
    (hSource : source.lower axis ≤ z ∧ z < source.upper axis)
    (hSourcePos : ∀ j ≠ axis, source.lower j < source.upper j)
    (hActive : ∀ p ∈ I, (obstacle p).lower axis ≤ z ∧ z < (obstacle p).upper axis)
    (hDisjoint : ∀ p ∈ I, Disjoint source.finsetCells (obstacle p).finsetCells) :
    (phaseLateralBox source axis f).lower ∈ (phaseLateralBox A axis f).finsetCells \
      I.biUnion (fun p => (phaseLateralBox (obstacle p) axis f).finsetCells) := by
  let u := Function.update source.lower axis z
  have hU : u ∈ source.finsetCells := by
    apply (source.mem_finsetCells_iff _).mpr
    intro j
    by_cases hj : j = axis
    · subst j
      simpa only [u, Function.update_self] using hSource
    · simp only [u, Function.update_of_ne hj]
      exact ⟨le_rfl, hSourcePos j hj⟩
  refine Finset.mem_sdiff.mpr ⟨?_, ?_⟩
  · apply ((phaseLateralBox A axis f).mem_finsetCells_iff _).mpr
    intro j
    have h := (hNest (axis.succAbove (f j)))
    have hp := hSourcePos (axis.succAbove (f j)) (Fin.succAbove_ne _ _)
    exact ⟨h.1, hp.trans_le h.2.2⟩
  · intro h
    obtain ⟨p, hp, hIn⟩ := Finset.mem_biUnion.mp h
    have hV : u ∈ (obstacle p).finsetCells := by
      apply ((obstacle p).mem_finsetCells_iff _).mpr
      intro j
      by_cases hj : j = axis
      · subst j
        simpa only [u, Function.update_self] using hActive p hp
      · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hj
        have hv := ((phaseLateralBox (obstacle p) axis f).mem_finsetCells_iff _).mp hIn (f.symm k)
        change (obstacle p).lower (axis.succAbove (f (f.symm k))) ≤ source.lower (axis.succAbove (f (f.symm k))) ∧
          source.lower (axis.succAbove (f (f.symm k))) < (obstacle p).upper (axis.succAbove (f (f.symm k))) at hv
        simpa only [f.apply_symm_apply, u, Function.update_of_ne (Fin.succAbove_ne _ _)] using hv
    exact Finset.disjoint_left.mp (hDisjoint p hp) hU hV

theorem fullHeightPlane_seed_of_lateral_free {ι : Type}
    (time : ℤ) (height : ℕ) (hHeight : 0 < height)
    (B : HalfOpenLatticeBox 2) (I : Finset ι) (rib : ι → HalfOpenLatticeBox 2)
    (u : Site 2) (hU : u ∈ B.finsetCells \ I.biUnion (fun p => (rib p).finsetCells)) :
    Fin.cons time u ∈ cohortCommonExterior (tailPrismBox time height B) I
      (fun p => tailPrismBox time height (rib p)) := by
  refine Finset.mem_sdiff.mpr ⟨?_, ?_⟩
  · rw [← tailPrismCells_box]
    exact (mem_tailPrismCells _ _ _ _).mpr ⟨le_rfl,
      by simpa only [Fin.cons_zero] using (lt_add_of_pos_right time (Int.natCast_pos.mpr hHeight)),
      (Finset.mem_sdiff.mp hU).1⟩
  · intro h
    obtain ⟨p, hp, hIn⟩ := Finset.mem_biUnion.mp h
    change Fin.cons time u ∈ (tailPrismBox time height (rib p)).finsetCells at hIn
    rw [← tailPrismCells_box] at hIn
    exact (Finset.mem_sdiff.mp hU).2 (Finset.mem_biUnion.mpr
      ⟨p, hp, ((mem_tailPrismCells _ _ _ _).mp hIn).2.2⟩)

theorem actualSingleMove_endpoint_seed {ι : Type}
    (A source : HalfOpenLatticeBox 3) (I : Finset ι) (obstacle : ι → HalfOpenLatticeBox 3)
    (axis : Fin 3) (f : Fin 2 ≃ Fin 2) (z time : ℤ) (height : ℕ) (hHeight : 0 < height)
    (hNest : source.IsNestedIn A)
    (hSource : source.lower axis ≤ z ∧ z < source.upper axis)
    (hSourcePos : ∀ j ≠ axis, source.lower j < source.upper j)
    (hActive : ∀ p ∈ I, (obstacle p).lower axis ≤ z ∧ z < (obstacle p).upper axis)
    (hDisjoint : ∀ p ∈ I, Disjoint source.finsetCells (obstacle p).finsetCells) :
    Fin.cons time (phaseLateralBox source axis f).lower ∈
      cohortCommonExterior (tailPrismBox time height (phaseLateralBox A axis f)) I
        (fun p => tailPrismBox time height (phaseLateralBox (obstacle p) axis f)) :=
  fullHeightPlane_seed_of_lateral_free time height hHeight _ I _ _
    (phaseLateral_source_lower_free A source I obstacle axis f z hNest hSource hSourcePos hActive hDisjoint)

end ContinuousRectangleTilings
