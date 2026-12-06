import Theorems.RectangleTilingsPositivePhaseCapIntersections
import Theorems.RectangleTilingsUnaryPaddedPhysicalDisjoint

/-! The native cap geometry sees whole padded faces only. Ports with a
different normal stay inside the central window. -/

set_option autoImplicit false
set_option maxHeartbeats 4600000
noncomputable section

namespace ContinuousRectangleTilings

open scoped Classical

theorem wallTrimmedGridCut_phase_of_inside (lo hi phase q : ℤ) (mesh : ℕ)
    (hq : q ∈ wallTrimmedGridCuts lo hi phase mesh) (hLower : lo < q) (hUpper : q < hi) :
    q ≡ phase [ZMOD (mesh : ℤ)] := by
  rcases Finset.mem_insert.mp hq with he | hq
  · exact (hLower.ne he.symm).elim
  rcases Finset.mem_insert.mp hq with he | hq
  · exact (hUpper.ne he).elim
  exact (Finset.mem_filter.mp hq).2

theorem TwoAxisCondition.exists_positiveRoundedUnaryCapIntersections_three {P : Finset (Box 3)}
    (hP : TwoAxisCondition P) (M : ℕ+) (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)) :
    ∃ cutoff : ℕ, ∀ {A : HalfOpenLatticeBox 3} {r : CollectorPhaseGroup M} {pad : ℕ}
      (W : SelectedLiteralPhaseWindow A r pad) (raw E : HalfOpenLatticeBox 3) (own : Fin 3)
      (basePhase : Site 3) (mesh growth clearance : ℕ),
    cutoff ≤ pad → (M : ℕ) ∣ mesh → pad + (M : ℕ) + growth ≤ clearance →
    raw.IsNestedIn E → E.IsNestedIn A →
    (∀ j, (cutoff : ℤ) ≤ raw.upper j - raw.lower j) →
    (∀ j, raw.lower j - E.lower j < (growth : ℤ) ∧ E.upper j - raw.upper j < (growth : ℤ)) →
    (∀ j ≠ own, A.lower j + (clearance : ℤ) ≤ raw.lower j ∧ raw.upper j + (clearance : ℤ) ≤ A.upper j) →
    (raw.lower own = A.lower own ∨ (clearance : ℤ) ≤ raw.lower own - A.lower own) →
    (raw.upper own = A.upper own ∨ (clearance : ℤ) ≤ A.upper own - raw.upper own) →
    raw.lower r.1 < W.finish → W.start < raw.upper r.1 →
    (∀ j ≠ r.1, E.lower j ∈ wallTrimmedGridCuts (A.lower j) (A.upper j) (basePhase j) mesh ∧
      E.upper j ∈ wallTrimmedGridCuts (A.lower j) (A.upper j) (basePhase j) mesh) →
    FiniteRegionTiling P (phaseCapCells A r.1 W.start W.finish ∩ E.finsetCells) := by
  obtain ⟨cutoff, fill⟩ := hP.exists_positivePhaseCapIntersections_three M hM
  refine ⟨cutoff, ?_⟩
  intro A r pad W raw E own basePhase mesh growth clearance hPad hMesh hClear hRaw hE hWidth hGrowth hMargins
    hBefore hAfter hMeetsL hMeetsR hGrid
  have depths : W.start - A.lower r.1 < ((pad + (M : ℕ) : ℕ) : ℤ) ∧
      A.upper r.1 - W.finish < ((pad + (M : ℕ) : ℕ) : ℤ) := ⟨W.lowerDepth, W.upperDepth⟩
  have hClearZ : ((pad + (M : ℕ) + growth : ℕ) : ℤ) ≤ (clearance : ℤ) := Int.ofNat_le.mpr hClear
  have hGrowthAxis := hGrowth r.1
  have capIn
      (hl : (clearance : ℤ) ≤ raw.lower r.1 - A.lower r.1)
      (hu : (clearance : ℤ) ≤ A.upper r.1 - raw.upper r.1) :
      W.start ≤ E.lower r.1 ∧ E.upper r.1 ≤ W.finish := by
    push_cast at hClearZ depths
    exact ⟨by omega, by omega⟩
  by_cases hOwn : own = r.1
  · subst own
    have dL : W.start = A.lower r.1 ∨ (cutoff : ℤ) ≤ W.start - A.lower r.1 := by
      have h := W.lowerAtWall
      split_ifs at h <;> first | exact Or.inl h | exact Or.inr ((Int.ofNat_le.mpr hPad).trans h)
    have dU : W.finish = A.upper r.1 ∨ (cutoff : ℤ) ≤ A.upper r.1 - W.finish := by
      have h : if A.upper r.1 ≡ (r.2.val : ℤ) [ZMOD (M : ℤ)] then W.finish = A.upper r.1
          else (pad : ℤ) ≤ A.upper r.1 - W.finish := W.upperAtWall
      split_ifs at h <;> first | exact Or.inl h | exact Or.inr ((Int.ofNat_le.mpr hPad).trans h)
    have below : W.start ≤ E.lower r.1 ∨ E.lower r.1 = A.lower r.1 ∧ W.start ≤ E.upper r.1 := by
      rcases hBefore with h | h
      · refine Or.inr ⟨le_antisymm ((hRaw r.1).1.trans h.le) (hE r.1).1, ?_⟩
        exact hMeetsR.le.trans (hRaw r.1).2.2
      · left
        push_cast at hClearZ depths
        omega
    have above : E.upper r.1 ≤ W.finish ∨ E.upper r.1 = A.upper r.1 ∧ E.lower r.1 ≤ W.finish := by
      rcases hAfter with h | h
      · refine Or.inr ⟨le_antisymm (hE r.1).2.2 (h.ge.trans (hRaw r.1).2.2), ?_⟩
        exact (hRaw r.1).1.trans hMeetsL.le
      · left
        push_cast at hClearZ depths
        omega
    obtain ⟨helper, hHelper⟩ := exists_ne r.1
    have hMargin := hMargins helper hHelper
    have hChange := hGrowth helper
    have hl : A.lower helper < E.lower helper := by push_cast at hClearZ; omega
    have hu : E.upper helper < A.upper helper := by push_cast at hClearZ; omega
    have ho := (hE helper).2.1
    have hp := wallTrimmedGridCut_phase_of_inside _ _ _ _ _ (hGrid helper hHelper).1 hl (ho.trans_lt hu)
    have hq := wallTrimmedGridCut_phase_of_inside _ _ _ _ _ (hGrid helper hHelper).2 (hl.trans_le ho) hu
    have hPeriod : (M : ℤ) ∣ E.upper helper - E.lower helper :=
      (Int.natCast_dvd_natCast.mpr hMesh).trans (Int.modEq_iff_dvd.mp (hp.trans hq.symm))
    exact fill A E r.1 helper W.start W.finish hHelper hE W.ordered dL dU below above
      (fun j _ => by have h := hRaw j; have hw := hWidth j; omega) hPeriod
  · have hMargin := hMargins r.1 (Ne.symm hOwn)
    have hCore := capIn (by omega) (by omega)
    have hApart := (phaseCaps_partition A r.1 W.start W.finish W.startInside W.ordered W.finishInside).1
    have hSub : E.finsetCells ⊆ (A.axisSlab r.1 W.start W.finish).finsetCells := by
      intro u hu
      have hB := (E.mem_finsetCells_iff u).mp hu
      have hA := (A.mem_finsetCells_iff u).mp (hE.finsetCells_subset hu)
      exact (A.mem_axisSlab_finsetCells r.1 _ _ u).mpr
        ⟨hCore.1.trans (hB r.1).1, (hB r.1).2.trans_le hCore.2, fun j _ => hA j⟩
    rw [Finset.disjoint_iff_inter_eq_empty.mp (hApart.mono_right hSub)]
    exact FiniteRegionTiling.empty P

end ContinuousRectangleTilings
