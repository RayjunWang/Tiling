import Theorems.RectangleTilingsContinuingPlateCapCharge
import Theorems.RectangleTilingsNeutralShellThree

/-! The literal clips of the stationary receivers inside a phase cap
are positive. A receiver either avoids a cap or covers its full normal
interval, leaving the designated periodic lateral side untouched. -/

set_option autoImplicit false
set_option maxHeartbeats 4300000
noncomputable section

namespace ContinuousRectangleTilings

theorem TwoAxisCondition.exists_positivePhaseCapIntersections_three {P : Finset (Box 3)}
    (hP : TwoAxisCondition P) (M : ℕ) (hM : ∀ R ∈ P, ∀ i, (R i : ℕ) ∣ M) :
    ∃ cutoff : ℕ,
    ∀ (A E : HalfOpenLatticeBox 3) (axis helper : Fin 3) (start finish : ℤ),
    helper ≠ axis → E.IsNestedIn A → start ≤ finish →
    (start = A.lower axis ∨ (cutoff : ℤ) ≤ start - A.lower axis) →
    (finish = A.upper axis ∨ (cutoff : ℤ) ≤ A.upper axis - finish) →
    (start ≤ E.lower axis ∨ E.lower axis = A.lower axis ∧ start ≤ E.upper axis) →
    (E.upper axis ≤ finish ∨ E.upper axis = A.upper axis ∧ E.lower axis ≤ finish) →
    (∀ j ≠ axis, (cutoff : ℤ) ≤ E.upper j - E.lower j) →
    ((M : ℤ) ∣ E.upper helper - E.lower helper) →
    FiniteRegionTiling P (phaseCapCells A axis start finish ∩ E.finsetCells) := by
  obtain ⟨cutoff, fill⟩ := hP.exists_periodicAxisBoxTiling_threshold_three M hM
  refine ⟨cutoff, ?_⟩
  intro A E axis helper start finish hAxis hNest hOrder hLeftDepth hRightDepth hLeft hRight hWidths hPeriod
  let lower := (A.axisSlab axis (A.lower axis) start).finsetCells ∩ E.finsetCells
  let upper := (A.axisSlab axis finish (A.upper axis)).finsetCells ∩ E.finsetCells
  have cap_eq (lo hi : ℤ) (hl : E.lower axis ≤ lo) (hh : hi ≤ E.upper axis) :
      (A.axisSlab axis lo hi).finsetCells ∩ E.finsetCells = (E.axisSlab axis lo hi).finsetCells := by
    ext u
    simp only [Finset.mem_inter, HalfOpenLatticeBox.mem_axisSlab_finsetCells]
    constructor
    · exact fun h => ⟨h.1.1, h.1.2.1, fun j _ => (E.mem_finsetCells_iff u).mp h.2 j⟩
    · intro h
      refine ⟨⟨h.1, h.2.1, ?_⟩, (E.mem_finsetCells_iff u).mpr ?_⟩
      · intro j hj
        have hh := h.2.2 j hj
        have hn := hNest j
        exact ⟨hn.1.trans hh.1, hh.2.trans_le hn.2.2⟩
      · intro j
        by_cases hj : j = axis
        · subst j
          exact ⟨hl.trans h.1, h.2.1.trans_le hh⟩
        · exact h.2.2 j hj
  have tile (lo hi : ℤ) (hw : (cutoff : ℤ) ≤ hi - lo) :
      FiniteRegionTiling P (E.axisSlab axis lo hi).finsetCells := by
    apply fill _ ?_ ⟨helper, ?_⟩
    · intro j
      by_cases hj : j = axis
      · subst j
        simpa only [HalfOpenLatticeBox.axisSlab, Function.update_self] using hw
      · simpa only [HalfOpenLatticeBox.axisSlab, Function.update_of_ne hj] using hWidths j hj
    · simpa only [HalfOpenLatticeBox.axisSlab, Function.update_of_ne hAxis] using hPeriod
  have hPosL : FiniteRegionTiling P lower := by
    by_cases h : start ≤ E.lower axis
    · have he : lower = ∅ := Finset.eq_empty_of_forall_notMem fun u hu => by
        obtain ⟨h₁, h₂⟩ := Finset.mem_inter.mp hu
        have hlo := ((E.mem_finsetCells_iff u).mp h₂ axis).1
        have hhi := ((A.mem_axisSlab_finsetCells axis _ _ u).mp h₁).2.1
        omega
      rw [he]
      exact FiniteRegionTiling.empty P
    · obtain ⟨hLo, hHi⟩ := hLeft.resolve_left h
      have hm : start ≠ A.lower axis := fun e => h (e.trans_le (hNest axis).1)
      change FiniteRegionTiling P ((A.axisSlab axis (A.lower axis) start).finsetCells ∩ E.finsetCells)
      rw [cap_eq (A.lower axis) start hLo.le hHi]
      exact tile (A.lower axis) start (hLeftDepth.resolve_left hm)
  have hPosR : FiniteRegionTiling P upper := by
    by_cases h : E.upper axis ≤ finish
    · have he : upper = ∅ := Finset.eq_empty_of_forall_notMem fun u hu => by
        obtain ⟨h₁, h₂⟩ := Finset.mem_inter.mp hu
        have hlo := ((A.mem_axisSlab_finsetCells axis _ _ u).mp h₁).1
        have hhi := ((E.mem_finsetCells_iff u).mp h₂ axis).2
        omega
      rw [he]
      exact FiniteRegionTiling.empty P
    · obtain ⟨hHi, hLo⟩ := hRight.resolve_left h
      have hm : finish ≠ A.upper axis := fun e => h ((hNest axis).2.2.trans e.symm.le)
      change FiniteRegionTiling P ((A.axisSlab axis finish (A.upper axis)).finsetCells ∩ E.finsetCells)
      rw [cap_eq finish (A.upper axis) hLo hHi.ge]
      exact tile finish (A.upper axis) (hRightDepth.resolve_left hm)
  have hSep : Disjoint lower upper := by
    apply Finset.disjoint_left.mpr
    intro u hu hv
    have hl := ((A.mem_axisSlab_finsetCells axis _ _ u).mp (Finset.mem_inter.mp hu).1).2.1
    have hr := ((A.mem_axisSlab_finsetCells axis _ _ u).mp (Finset.mem_inter.mp hv).1).1
    omega
  have hRegion : phaseCapCells A axis start finish ∩ E.finsetCells = lower ∪ upper := by
    ext u
    simp only [phaseCapCells, lower, upper, Finset.mem_union, Finset.mem_inter]
    tauto
  exact hRegion.symm ▸ hPosL.union hPosR hSep

end ContinuousRectangleTilings
