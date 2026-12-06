import Theorems.RectangleTilingsPhaseCarrierCaps
import Theorems.RectangleTilingsProjectedForeignFamily

/-! Align the actual stationary carrier using its already periodic
movie interval and a perpendicular periodic side from positive padding. -/

set_option autoImplicit false
set_option maxHeartbeats 2300000
noncomputable section

namespace ContinuousRectangleTilings

theorem TwoAxisCondition.exists_uniform_alignProjectedContinuingPlate_four {P : Finset (Box 4)}
    (hP : TwoAxisCondition P) :
    ∃ C : ℕ, ∀ (M : ℕ+) (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)),
    ∀ (A B : HalfOpenLatticeBox 3) (movie : Fin 4) (axis helper : Fin 3)
      (time : ℤ) (height : ℕ) (start finish phase : ℤ),
      axis ≠ helper → (M : ℕ) ∣ height → C ≤ height →
      ((M : ℤ) ∣ B.upper helper - B.lower helper) →
      (∀ j ≠ axis, (C : ℤ) ≤ B.upper j - B.lower j) →
      B.IsNestedIn A →
      A.lower axis ≤ start → finish ≤ A.upper axis → start ≤ finish →
      start ≡ phase [ZMOD (M : ℤ)] → finish ≡ phase [ZMOD (M : ℤ)] →
      B.lower axis < finish → start < B.upper axis →
      (B.lower axis ≤ start ∨ (C : ℤ) + (M : ℤ) ≤ B.lower axis - start) →
      (finish ≤ B.upper axis ∨ (C : ℤ) + (M : ℤ) ≤ finish - B.upper axis) →
      ∃ E : HalfOpenLatticeBox 3, E.IsNestedIn A ∧ B.IsNestedIn E ∧
        max start (E.lower axis) ≡ phase [ZMOD (M : ℤ)] ∧
        min finish (E.upper axis) ≡ phase [ZMOD (M : ℤ)] ∧
        (E.lower axis < start → E.lower axis = B.lower axis) ∧
        (finish < E.upper axis → E.upper axis = B.upper axis) ∧
        (∀ j ≠ axis, E.lower j = B.lower j ∧ E.upper j = B.upper j) ∧
        (∀ j, B.lower j - E.lower j < (C : ℤ) + (M : ℤ) ∧
          E.upper j - B.upper j < (C : ℤ) + (M : ℤ)) ∧
        FiniteRegionTiling P (extrudedRegion movie time height (E.finsetCells \ B.finsetCells)) := by
  obtain ⟨C, align⟩ := hP.exists_uniform_positive_phaseCarrier_acrossCaps_four
  refine ⟨C, ?_⟩
  intro M hM A B movie axis helper time height start finish phase hAxes hPeriod hHeight hHelper hWidth hBA
    hStart hFinish hOrder hPL hPU hMeetL hMeetU hLo hHi
  let A₄ := extrudedBox movie time height A
  let B₄ := extrudedBox movie time height B
  let target := movie.succAbove axis
  have hT : target ≠ movie := Fin.succAbove_ne _ _
  have hN (j : Fin 3) :
      B₄.lower (movie.succAbove j) = B.lower j ∧ B₄.upper (movie.succAbove j) = B.upper j :=
    ⟨extrudedBox_transverse_lower _ _ _ _ _, extrudedBox_transverse_upper _ _ _ _ _⟩
  have hA (j : Fin 3) :
      A₄.lower (movie.succAbove j) = A.lower j ∧ A₄.upper (movie.succAbove j) = A.upper j :=
    ⟨extrudedBox_transverse_lower _ _ _ _ _, extrudedBox_transverse_upper _ _ _ _ _⟩
  have hNest : B₄.IsNestedIn A₄ := by
    intro j
    obtain rfl | ⟨k, rfl⟩ := Fin.eq_self_or_eq_succAbove movie j
    · simp [A₄, B₄, extrudedBox_normal_lower, extrudedBox_normal_upper]
    · simpa only [(hA k).1, (hA k).2, (hN k).1, (hN k).2] using hBA k
  have hW (j : Fin 4) (hj : j ≠ target) : (C : ℤ) ≤ B₄.upper j - B₄.lower j := by
    obtain rfl | ⟨k, rfl⟩ := Fin.eq_self_or_eq_succAbove movie j
    · simpa only [B₄, extrudedBox_normal_lower, extrudedBox_normal_upper, add_sub_cancel_left] using
        (Int.ofNat_le.mpr hHeight)
    · rw [(hN k).1, (hN k).2]
      exact hWidth k (fun h => hj (congrArg movie.succAbove h))
  have hMoviePeriod : (M : ℤ) ∣ B₄.upper movie - B₄.lower movie := by
    simpa only [B₄, extrudedBox_normal_lower, extrudedBox_normal_upper, add_sub_cancel_left] using
      (Int.natCast_dvd_natCast.mpr hPeriod)
  have hHelperPeriod : (M : ℤ) ∣ B₄.upper (movie.succAbove helper) - B₄.lower (movie.succAbove helper) := by
    rwa [(hN helper).1, (hN helper).2]
  have hHelperTarget : movie.succAbove helper ≠ target :=
    fun h => hAxes.symm (Fin.succAbove_right_injective h)
  obtain ⟨lo, hi, hEA, hBE, hLowerP, hUpperP, hLoSame, hHiSame, hLoBound, hHiBound, hFill⟩ :=
    align M hM A₄ B₄ target start finish phase (by rwa [(hA axis).1]) (by rwa [(hA axis).2])
      hOrder hPL hPU hNest (by rwa [(hN axis).1]) (by rwa [(hN axis).2])
      (by rwa [(hN axis).1]) (by rwa [(hN axis).2]) hW
      ⟨movie, movie.succAbove helper, (Fin.succAbove_ne movie helper).symm, hT.symm, hHelperTarget,
        hMoviePeriod, hHelperPeriod⟩
  have hNT : B₄.lower target = B.lower axis ∧ B₄.upper target = B.upper axis := hN axis
  let E := B.axisSlab axis lo hi
  have hEq : B₄.axisSlab target lo hi = extrudedBox movie time height E := by
    apply HalfOpenLatticeBox.ext <;> funext j
    all_goals
      obtain rfl | ⟨k, rfl⟩ := Fin.eq_self_or_eq_succAbove movie j
      · simp [B₄, HalfOpenLatticeBox.axisSlab, Function.update_of_ne hT.symm,
          extrudedBox_normal_lower, extrudedBox_normal_upper]
      · by_cases h : k = axis
        · subst k
          simp [target, E, HalfOpenLatticeBox.axisSlab, extrudedBox_transverse_lower, extrudedBox_transverse_upper]
        · have hk : movie.succAbove k ≠ target := fun he => h (Fin.succAbove_right_injective he)
          simp [E, h, hk, HalfOpenLatticeBox.axisSlab,
            (hN k).1, (hN k).2, extrudedBox_transverse_lower, extrudedBox_transverse_upper]
  rw [hEq] at hEA hBE hFill
  have hAxis : E.lower axis = lo ∧ E.upper axis = hi := by simp [E, HalfOpenLatticeBox.axisSlab]
  have hTrans (j : Fin 3) (hj : j ≠ axis) : E.lower j = B.lower j ∧ E.upper j = B.upper j := by
    simp [E, HalfOpenLatticeBox.axisSlab, Function.update_of_ne hj]
  refine ⟨E, ?_, ?_, hAxis.1.symm ▸ hLowerP, hAxis.2.symm ▸ hUpperP, ?_, ?_, hTrans, ?_, ?_⟩
  · intro j
    simpa only [extrudedBox_transverse_lower, extrudedBox_transverse_upper, (hA j).1, (hA j).2] using
      hEA (movie.succAbove j)
  · intro j
    simpa only [extrudedBox_transverse_lower, extrudedBox_transverse_upper, (hN j).1, (hN j).2] using
      hBE (movie.succAbove j)
  · intro h
    rw [hAxis.1] at h ⊢
    exact (hLoSame h).trans hNT.1
  · intro h
    rw [hAxis.2] at h ⊢
    exact (hHiSame h).trans hNT.2
  · intro j
    by_cases hj : j = axis
    · subst j
      rw [hAxis.1, hAxis.2]
      exact ⟨(congrArg (fun x : ℤ => x - lo) hNT.1.symm).trans_lt hLoBound,
        (congrArg (fun x : ℤ => hi - x) hNT.2.symm).trans_lt hHiBound⟩
    · obtain ⟨hl, hu⟩ := hTrans j hj
      have hm : (0 : ℤ) < (M : ℤ) := by exact_mod_cast M.pos
      rw [hl, hu, sub_self, sub_self]
      omega
  · rwa [extrudedRegion_sdiff_set, extrudedRegion_box, extrudedRegion_box]

theorem TwoAxisCondition.exists_alignProjectedContinuingPlate_four {P : Finset (Box 4)}
    (hP : TwoAxisCondition P) (M : ℕ+)
    (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)) :
    ∃ C : ℕ, ∀ (A B : HalfOpenLatticeBox 3) (movie : Fin 4) (axis helper : Fin 3)
      (time : ℤ) (height : ℕ) (start finish phase : ℤ),
      axis ≠ helper → (M : ℕ) ∣ height → C ≤ height →
      ((M : ℤ) ∣ B.upper helper - B.lower helper) →
      (∀ j ≠ axis, (C : ℤ) ≤ B.upper j - B.lower j) →
      B.IsNestedIn A →
      A.lower axis ≤ start → finish ≤ A.upper axis → start ≤ finish →
      start ≡ phase [ZMOD (M : ℤ)] → finish ≡ phase [ZMOD (M : ℤ)] →
      B.lower axis < finish → start < B.upper axis →
      (B.lower axis ≤ start ∨ (C : ℤ) + (M : ℤ) ≤ B.lower axis - start) →
      (finish ≤ B.upper axis ∨ (C : ℤ) + (M : ℤ) ≤ finish - B.upper axis) →
      ∃ E : HalfOpenLatticeBox 3, E.IsNestedIn A ∧ B.IsNestedIn E ∧
        max start (E.lower axis) ≡ phase [ZMOD (M : ℤ)] ∧
        min finish (E.upper axis) ≡ phase [ZMOD (M : ℤ)] ∧
        (E.lower axis < start → E.lower axis = B.lower axis) ∧
        (finish < E.upper axis → E.upper axis = B.upper axis) ∧
        (∀ j ≠ axis, E.lower j = B.lower j ∧ E.upper j = B.upper j) ∧
        (∀ j, B.lower j - E.lower j < (C : ℤ) + (M : ℤ) ∧
          E.upper j - B.upper j < (C : ℤ) + (M : ℤ)) ∧
        FiniteRegionTiling P (extrudedRegion movie time height (E.finsetCells \ B.finsetCells)) := by
  obtain ⟨C, solve⟩ := hP.exists_uniform_alignProjectedContinuingPlate_four
  exact ⟨C, solve M hM⟩

end ContinuousRectangleTilings