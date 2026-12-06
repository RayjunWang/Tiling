import Theorems.RectangleTilingsAbsorbingStationaryRod

/-! Close a continuing carrier across each literal phase cap. Only the
enclosure changes: the raw hole and its original endpoint are unchanged.
Every added cap slab is positive using the helper and movie periods. -/

set_option autoImplicit false
set_option maxHeartbeats 5000000
noncomputable section

namespace ContinuousRectangleTilings

private theorem extrudedBox_axisSlab_commute (R : HalfOpenLatticeBox 3) (movie : Fin 4) (time : ℤ) (height : ℕ)
    (j : Fin 3) (lo hi : ℤ) :
    (extrudedBox movie time height R).axisSlab (movie.succAbove j) lo hi =
      extrudedBox movie time height (R.axisSlab j lo hi) := by
  apply HalfOpenLatticeBox.ext <;> funext k
  all_goals
    obtain rfl | ⟨q, rfl⟩ := Fin.eq_self_or_eq_succAbove movie k
    · simp only [HalfOpenLatticeBox.axisSlab, Function.update_of_ne (Fin.succAbove_ne k j).symm,
        extrudedBox_normal_lower, extrudedBox_normal_upper]
    · by_cases h : q = j
      · subst q
        simp only [HalfOpenLatticeBox.axisSlab, Function.update_self, extrudedBox_transverse_lower, extrudedBox_transverse_upper]
      · have hj : movie.succAbove q ≠ movie.succAbove j := fun he => h (Fin.succAbove_right_injective he)
        simp only [HalfOpenLatticeBox.axisSlab, Function.update_of_ne h, Function.update_of_ne hj,
          extrudedBox_transverse_lower, extrudedBox_transverse_upper]

private theorem extruded_axisSlab_positive_rodPadding {P : Finset (Box 4)} (M : ℕ+) (C : ℕ)
    (fill : ∀ (B : HalfOpenLatticeBox 4), (∀ j, (C : ℤ) ≤ B.upper j - B.lower j) →
      (∃ i j : Fin 4, i ≠ j ∧ (M : ℤ) ∣ B.upper i - B.lower i ∧ (M : ℤ) ∣ B.upper j - B.lower j) →
      FiniteRegionTiling P B.finsetCells)
    (R : HalfOpenLatticeBox 3) (movie : Fin 4) (time : ℤ) (height : ℕ)
    (j helper : Fin 3) (lo hi : ℤ) (hne : helper ≠ j)
    (hR : R.lower j ≤ R.upper j) (hLo : lo ≤ R.lower j) (hHi : R.upper j ≤ hi)
    (hL : lo = R.lower j ∨ (C : ℤ) ≤ R.lower j - lo)
    (hU : hi = R.upper j ∨ (C : ℤ) ≤ hi - R.upper j)
    (hWidth : ∀ k ≠ j, (C : ℤ) ≤ R.upper k - R.lower k)
    (hHeight : C ≤ height) (hMovie : (M : ℕ) ∣ height) (hHelper : (M : ℤ) ∣ R.upper helper - R.lower helper) :
    FiniteRegionTiling P (extrudedRegion movie time height ((R.axisSlab j lo hi).finsetCells \ R.finsetCells)) := by
  let B := extrudedBox movie time height R
  let J := movie.succAbove j
  have hLower (k : Fin 3) : B.lower (movie.succAbove k) = R.lower k := extrudedBox_transverse_lower _ _ _ _ _
  have hUpper (k : Fin 3) : B.upper (movie.succAbove k) = R.upper k := extrudedBox_transverse_upper _ _ _ _ _
  have hFat (k : Fin 4) (hk : k ≠ J) : (C : ℤ) ≤ B.upper k - B.lower k := by
    obtain rfl | ⟨l, rfl⟩ := Fin.eq_self_or_eq_succAbove movie k
    · simpa only [B, extrudedBox_normal_lower, extrudedBox_normal_upper, add_sub_cancel_left]
        using (Int.ofNat_le.mpr hHeight)
    · rw [hLower, hUpper]
      exact hWidth l (fun he => hk (congrArg movie.succAbove he))
  have hPeriod : ∃ p q : Fin 4, p ≠ q ∧ p ≠ J ∧ q ≠ J ∧
      (M : ℤ) ∣ B.upper p - B.lower p ∧ (M : ℤ) ∣ B.upper q - B.lower q := by
    refine ⟨movie, movie.succAbove helper, (Fin.succAbove_ne _ _).symm, (Fin.succAbove_ne _ _).symm,
      fun he => hne (Fin.succAbove_right_injective he), ?_, ?_⟩
    · simpa only [B, extrudedBox_normal_lower, extrudedBox_normal_upper, add_sub_cancel_left]
        using (Int.natCast_dvd_natCast.mpr hMovie)
    · rwa [hLower, hUpper]
  have hh := axisSlab_positive_padding_four M C fill B J lo hi
    (by rwa [show J = movie.succAbove j from rfl, hLower, hUpper])
    (by rwa [show J = movie.succAbove j from rfl, hLower])
    (by rwa [show J = movie.succAbove j from rfl, hUpper])
    (by rwa [show J = movie.succAbove j from rfl, hLower])
    (by rwa [show J = movie.succAbove j from rfl, hUpper]) hFat hPeriod
  rwa [extrudedRegion_sdiff_set, extrudedRegion_box, extrudedRegion_box, ← extrudedBox_axisSlab_commute]

private theorem extruded_rodPadding_union {P : Finset (Box 4)} (movie : Fin 4) (time : ℤ) (height : ℕ)
    {U V W : Finset (Site 3)} (hUV : U ⊆ V) (hVW : V ⊆ W)
    (hA : FiniteRegionTiling P (extrudedRegion movie time height (V \ U)))
    (hB : FiniteRegionTiling P (extrudedRegion movie time height (W \ V))) :
    FiniteRegionTiling P (extrudedRegion movie time height (W \ U)) := by
  classical
  have hDisj : Disjoint (V \ U) (W \ V) := Finset.disjoint_left.mpr fun _ hv hw =>
    (Finset.mem_sdiff.mp hw).2 (Finset.mem_sdiff.mp hv).1
  have hCov : (V \ U) ∪ (W \ V) = W \ U := by
    ext x
    simp only [Finset.mem_union, Finset.mem_sdiff]
    by_cases hx : x ∈ V
    · simp only [hx, true_and, not_true_eq_false, and_false, or_false]
      exact ⟨fun h => ⟨hVW hx, h⟩, And.right⟩
    · have hu : x ∉ U := fun h => hx (hUV h)
      simp [hx, hu]
  have h := hA.union hB (extrudedRegion_disjoint movie time height hDisj)
  have hAppend : extrudedRegion movie time height (V \ U) ∪ extrudedRegion movie time height (W \ V) =
      extrudedRegion movie time height ((V \ U) ∪ (W \ V)) := by
    ext x
    simp only [Finset.mem_union, mem_extrudedRegion]
    tauto
  rwa [hAppend, hCov] at h

theorem exists_capClosedContinuingBox {P : Finset (Box 4)} (M : ℕ+) (cutoff : ℕ)
    (fill : ∀ B : HalfOpenLatticeBox 4, (∀ j, (cutoff : ℤ) ≤ B.upper j - B.lower j) →
      (∃ i j : Fin 4, i ≠ j ∧ (M : ℤ) ∣ B.upper i - B.lower i ∧
        (M : ℤ) ∣ B.upper j - B.lower j) → FiniteRegionTiling P B.finsetCells)
    (A raw R : HalfOpenLatticeBox 3) (movie : Fin 4) (target helper : Fin 3)
    (time : ℤ) (height : ℕ) (start finish phase : ℤ) (capDepth : ℕ)
    (hHelper : helper ≠ target) (hRA : R.IsNestedIn A)
    (hWidth : ∀ j ≠ target, (cutoff : ℤ) ≤ R.upper j - R.lower j)
    (hHeight : cutoff ≤ height) (hMovie : (M : ℕ) ∣ height)
    (hPeriod : (M : ℤ) ∣ R.upper helper - R.lower helper)
    (hStart : A.lower target ≤ start) (hFinish : finish ≤ A.upper target)
    (hOrder : start ≤ finish)
    (hMeetL : R.lower target < finish) (hMeetU : start < R.upper target)
    (hPhaseL : max start (R.lower target) ≡ phase [ZMOD (M : ℤ)])
    (hPhaseU : min finish (R.upper target) ≡ phase [ZMOD (M : ℤ)])
    (hStartPhase : start ≡ phase [ZMOD (M : ℤ)])
    (hFinishPhase : finish ≡ phase [ZMOD (M : ℤ)])
    (hRawL : R.lower target < start → R.lower target = raw.lower target)
    (hRawU : finish < R.upper target → R.upper target = raw.upper target)
    (hWallL : raw.lower target = A.lower target ∨
      (cutoff : ℤ) ≤ raw.lower target - A.lower target)
    (hWallU : raw.upper target = A.upper target ∨
      (cutoff : ℤ) ≤ A.upper target - raw.upper target)
    (hDepthL : start - A.lower target ≤ (capDepth : ℤ))
    (hDepthU : A.upper target - finish ≤ (capDepth : ℤ)) :
    ∃ E : HalfOpenLatticeBox 3, R.IsNestedIn E ∧ E.IsNestedIn A ∧
      max start (E.lower target) ≡ phase [ZMOD (M : ℤ)] ∧
      min finish (E.upper target) ≡ phase [ZMOD (M : ℤ)] ∧
      (∀ j ≠ target, E.lower j = R.lower j ∧ E.upper j = R.upper j) ∧
      (∀ j, R.lower j - E.lower j ≤ (capDepth : ℤ) ∧
        E.upper j - R.upper j ≤ (capDepth : ℤ)) ∧
      ((((E.upper target ≤ A.lower target ∨ start ≤ E.lower target) ∨
          E.lower target ≤ A.lower target ∧ start ≤ E.upper target)) ∧
        (((E.upper target ≤ finish ∨ A.upper target ≤ E.lower target) ∨
          E.lower target ≤ finish ∧ A.upper target ≤ E.upper target))) ∧
      FiniteRegionTiling P (extrudedRegion movie time height (E.finsetCells \ R.finsetCells)) := by
  classical
  let lo := if R.lower target < start then A.lower target else R.lower target
  let hi := if finish < R.upper target then A.upper target else R.upper target
  let E := R.axisSlab target lo hi
  have hLo : A.lower target ≤ lo ∧ lo ≤ R.lower target ∧
      (lo = R.lower target ∨ (cutoff : ℤ) ≤ R.lower target - lo) ∧
      R.lower target - lo ≤ (capDepth : ℤ) := by
    by_cases h : R.lower target < start
    · simp only [lo, if_pos h]
      refine ⟨le_rfl, (hRA target).1, ?_, by omega⟩
      rw [hRawL h]
      exact hWallL.imp Eq.symm id
    · simp only [lo, if_neg h, sub_self, le_refl, true_and]
      exact ⟨(hRA target).1, Or.inl trivial, Int.natCast_nonneg _⟩
  have hHi : R.upper target ≤ hi ∧ hi ≤ A.upper target ∧
      (hi = R.upper target ∨ (cutoff : ℤ) ≤ hi - R.upper target) ∧
      hi - R.upper target ≤ (capDepth : ℤ) := by
    by_cases h : finish < R.upper target
    · simp only [hi, if_pos h]
      refine ⟨(hRA target).2.2, le_rfl, ?_, by omega⟩
      rw [hRawU h]
      exact hWallU.imp Eq.symm id
    · simp only [hi, if_neg h, sub_self, le_refl, true_and]
      exact ⟨(hRA target).2.2, Or.inl trivial, Int.natCast_nonneg _⟩
  have hInner : R.IsNestedIn E := by
    intro j
    by_cases h : j = target
    · subst j
      simpa only [E, HalfOpenLatticeBox.axisSlab, Function.update_self] using
        And.intro hLo.2.1 (And.intro (hRA target).2.1 hHi.1)
    · simpa only [E, HalfOpenLatticeBox.axisSlab, Function.update_of_ne h, le_refl,
        true_and, and_true] using (hRA j).2.1
  have hOuter : E.IsNestedIn A := by
    intro j
    by_cases h : j = target
    · subst j
      simpa only [E, HalfOpenLatticeBox.axisSlab, Function.update_self] using
        And.intro hLo.1 (And.intro (hLo.2.1.trans ((hRA target).2.1.trans hHi.1)) hHi.2.1)
    · simpa only [E, HalfOpenLatticeBox.axisSlab, Function.update_of_ne h] using hRA j
  have hTang (j : Fin 3) (hj : j ≠ target) : E.lower j = R.lower j ∧ E.upper j = R.upper j := by
    simp only [E, HalfOpenLatticeBox.axisSlab, Function.update_of_ne hj, and_self]
  have hEnds : E.lower target = lo ∧ E.upper target = hi := by
    simp only [E, HalfOpenLatticeBox.axisSlab, Function.update_self, and_self]
  refine ⟨E, hInner, hOuter, ?_, ?_, hTang, ?_, ?_, ?_⟩
  · by_cases h : R.lower target < start
    · rw [hEnds.1, show lo = A.lower target from if_pos h, max_eq_left hStart]
      exact hStartPhase
    · rw [hEnds.1, show lo = R.lower target from if_neg h]
      exact hPhaseL
  · by_cases h : finish < R.upper target
    · rw [hEnds.2, show hi = A.upper target from if_pos h, min_eq_left hFinish]
      exact hFinishPhase
    · rw [hEnds.2, show hi = R.upper target from if_neg h]
      exact hPhaseU
  · intro j
    by_cases h : j = target
    · subst j
      rw [hEnds.1, hEnds.2]
      exact ⟨hLo.2.2.2, hHi.2.2.2⟩
    · rw [(hTang j h).1, (hTang j h).2]
      exact ⟨by omega, by omega⟩
  · constructor
    · by_cases h : R.lower target < start
      · apply Or.inr
        rw [hEnds.1, show lo = A.lower target from if_pos h]
        refine ⟨le_rfl, ?_⟩
        by_cases hu : finish < R.upper target
        · rw [hEnds.2, show hi = A.upper target from if_pos hu]
          exact hOrder.trans hFinish
        · rw [hEnds.2, show hi = R.upper target from if_neg hu]
          exact hMeetU.le
      · apply Or.inl ∘ Or.inr
        rw [hEnds.1, show lo = R.lower target from if_neg h]
        omega
    · by_cases h : finish < R.upper target
      · apply Or.inr
        rw [hEnds.2, show hi = A.upper target from if_pos h]
        refine ⟨?_, le_rfl⟩
        by_cases hl : R.lower target < start
        · rw [hEnds.1, show lo = A.lower target from if_pos hl]
          exact hStart.trans hOrder
        · rw [hEnds.1, show lo = R.lower target from if_neg hl]
          exact hMeetL.le
      · apply Or.inl ∘ Or.inl
        rw [hEnds.2, show hi = R.upper target from if_neg h]
        omega
  · exact extruded_axisSlab_positive_rodPadding M cutoff fill R movie time height target helper lo hi
      hHelper (hRA target).2.1 hLo.2.1 hHi.1 hLo.2.2.1 hHi.2.2.1
      hWidth hHeight hMovie hPeriod

end ContinuousRectangleTilings

