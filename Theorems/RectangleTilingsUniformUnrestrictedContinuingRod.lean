import Theorems.RectangleTilingsNearWallRodPadding
import Theorems.RectangleTilingsWindowEnteringRod
import Theorems.RectangleTilingsNearPhaseCutPadding

/-! Fixed-mesh, positive enlargements of literal stationary rod footprints. -/

set_option autoImplicit false
set_option maxHeartbeats 4000000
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

/-- Positive fixed-mesh enlargement with genuine near-wall absorption. The
short helper has late room on both sides; every other lateral side needs only
the fixed filling cutoff and one late-far endpoint. Original cells are kept. -/
theorem TwoAxisCondition.exists_uniform_unrestrictedContinuingRod_four {P : Finset (Box 4)}
    (hP : TwoAxisCondition P) :
    ∃ C : ℕ, 0 < C ∧ ∀ (M : ℕ+) (_hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)),
    ∀ (mesh : ℕ), 0 < mesh → (M : ℕ) ∣ mesh →
    ∀ (A R : HalfOpenLatticeBox 3) (movie : Fin 4) (own target helper : Fin 3)
      (gridPhase : Site 3) (time : ℤ) (height : ℕ) (start finish phase : ℤ) (capDepth : ℕ),
    helper ≠ own → helper ≠ target →
    R.IsNestedIn A → (∀ j, (C : ℤ) ≤ R.upper j - R.lower j) →
    (M : ℤ) ∣ R.upper own - R.lower own → C ≤ height → (M : ℕ) ∣ height →
    (∀ j,
      (R.lower j = A.lower j ∨ (C : ℤ) ≤ R.lower j - A.lower j) ∧
      (R.upper j = A.upper j ∨ (C : ℤ) ≤ A.upper j - R.upper j)) →
    (((C + 3 * mesh : ℕ) : ℤ) ≤ R.lower helper - A.lower helper ∧
      ((C + 3 * mesh : ℕ) : ℤ) ≤ A.upper helper - R.upper helper) →
    (∀ j ≠ target, ((C + 3 * mesh : ℕ) : ℤ) ≤ R.lower j - A.lower j ∨
      ((C + 3 * mesh : ℕ) : ℤ) ≤ A.upper j - R.upper j) →
    A.lower helper < R.lower helper → R.upper helper < A.upper helper →
    A.lower target ≤ start → finish ≤ A.upper target → start ≤ finish →
    start ≡ phase [ZMOD (M : ℤ)] → finish ≡ phase [ZMOD (M : ℤ)] →
    2 * (((M : ℕ) * (C + 1) : ℕ) : ℤ) ≤ finish - start →
    start - A.lower target ≤ (capDepth : ℤ) → A.upper target - finish ≤ (capDepth : ℤ) →
    ∃ E : HalfOpenLatticeBox 3, R.IsNestedIn E ∧ E.IsNestedIn A ∧
      max start (E.lower target) ≡ phase [ZMOD (M : ℤ)] ∧
      min finish (E.upper target) ≡ phase [ZMOD (M : ℤ)] ∧
      (((E.upper target ≤ A.lower target ∨ start ≤ E.lower target) ∨
        E.lower target ≤ A.lower target ∧ start ≤ E.upper target)) ∧
      (((E.upper target ≤ finish ∨ A.upper target ≤ E.lower target) ∨
        E.lower target ≤ finish ∧ A.upper target ≤ E.upper target)) ∧
      ((M : ℤ) ∣ E.upper helper - E.lower helper) ∧
      (∀ j ≠ target,
        E.lower j ∈ wallTrimmedGridCuts (A.lower j) (A.upper j) (gridPhase j) mesh ∧
        E.upper j ∈ wallTrimmedGridCuts (A.lower j) (A.upper j) (gridPhase j) mesh ∧
        (A.lower j < E.lower j ∨ E.upper j < A.upper j)) ∧
      (∀ j, R.lower j - E.lower j < ((C + 3 * mesh + 2 * capDepth + (C + (M : ℕ)) + (M : ℕ) * (C + 1) : ℕ) : ℤ) ∧
        E.upper j - R.upper j < ((C + 3 * mesh + 2 * capDepth + (C + (M : ℕ)) + (M : ℕ) * (C + 1) : ℕ) : ℤ)) ∧
      FiniteRegionTiling P (extrudedRegion movie time height (E.finsetCells \ R.finsetCells)) ∧
      E.lower target < finish ∧ start < E.upper target := by
  obtain ⟨p, fill⟩ := exists_uniform_twoPeriodicBoxTiling_threshold_four hP
  obtain ⟨q, align⟩ := hP.exists_uniform_alignProjectedContinuingPlate_four
  let C := max 1 (max p q)
  have hp : p ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have hq : q ≤ C := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨C, (by decide : 0 < (1 : ℕ)).trans_le (le_max_left _ _), ?_⟩
  intro M hM mesh hMesh hMeshPeriod A R movie own target helper gridPhase time height start finish phase capDepth
    hHelperOwn hHelperTarget hRA hWidth hOwn hHeight hMovie hWall hHelperWall hFar hhLo hhUp hStart hFinish hWindow
    hPhaseL hPhaseU hWideWindow hDepthL hDepthU
  have hOthers : ∀ a b : Fin 3, a ≠ b → ∃ c : Fin 3, c ≠ a ∧ c ≠ b ∧ ∀ j ≠ a, j = b ∨ j = c := by decide
  obtain ⟨other, hOtherTarget, hOtherHelper, hCover⟩ := hOthers target helper hHelperTarget.symm
  have hMeshM : (M : ℤ) ∣ (mesh : ℤ) := Int.natCast_dvd_natCast.mpr hMeshPeriod
  have hMeshSize : (M : ℕ) ≤ mesh := Nat.le_of_dvd hMesh hMeshPeriod
  have hPad : p ≤ C + mesh := hp.trans (Nat.le_add_right _ _)
  have hMargins :
      (R.lower helper = A.lower helper ∨ ((C + mesh + 2 * mesh : ℕ) : ℤ) ≤ R.lower helper - A.lower helper) ∧
      (R.upper helper = A.upper helper ∨ ((C + mesh + 2 * mesh : ℕ) : ℤ) ≤ A.upper helper - R.upper helper) := by
    exact ⟨Or.inr (by simpa only [show C + mesh + 2 * mesh = C + 3 * mesh by omega] using hHelperWall.1),
      Or.inr (by simpa only [show C + mesh + 2 * mesh = C + 3 * mesh by omega] using hHelperWall.2)⟩
  obtain ⟨l₁, u₁, hR₁, hA₁, hLower₁, hUpper₁, hGrowthL₁, hGrowthU₁, hPhaseL₁, hPhaseU₁⟩ :=
    exists_fixedMeshRod_axisPadding A R helper (gridPhase helper) mesh (C + mesh) hMesh hRA
      hMargins.1 hMargins.2
  let R₁ := R.axisSlab helper l₁ u₁
  have hSame₁ (j : Fin 3) (hj : j ≠ helper) : R₁.lower j = R.lower j ∧ R₁.upper j = R.upper j := by
    simp only [R₁, HalfOpenLatticeBox.axisSlab, Function.update_of_ne hj, and_self]
  have hEnds₁ : R₁.lower helper = l₁ ∧ R₁.upper helper = u₁ := by
    simp only [R₁, HalfOpenLatticeBox.axisSlab, Function.update_self, and_self]
  have hPeriod₁ : (M : ℤ) ∣ R₁.upper helper - R₁.lower helper := by
    have hl : l₁ ≡ gridPhase helper [ZMOD (mesh : ℤ)] := by
      have h := hPhaseL₁
      rw [if_neg hhLo.ne'] at h
      exact h.1
    have hu : u₁ ≡ gridPhase helper [ZMOD (mesh : ℤ)] := by
      have h := hPhaseU₁
      rw [if_neg hhUp.ne] at h
      exact h.1
    rw [hEnds₁.1, hEnds₁.2]
    exact ((hl.trans hu.symm).of_dvd hMeshM).dvd
  have hPositive₁ : FiniteRegionTiling P (extrudedRegion movie time height (R₁.finsetCells \ R.finsetCells)) := by
    apply extruded_axisSlab_positive_rodPadding M p (fill M hM) R movie time height helper own l₁ u₁ hHelperOwn.symm
      (hRA helper).2.1 (hEnds₁.1 ▸ (hR₁ helper).1) (hEnds₁.2 ▸ (hR₁ helper).2.2)
      (hLower₁.imp id fun h => (Int.ofNat_le.mpr hPad).trans h)
      (hUpper₁.imp id fun h => (Int.ofNat_le.mpr hPad).trans h)
      (fun j _ => (Int.ofNat_le.mpr hp).trans (hWidth j)) (hp.trans hHeight) hMovie hOwn
  obtain ⟨l₂, u₂, hR₂, hA₂, hLower₂, hUpper₂, hGrowthL₂, hGrowthU₂, hGridL₂, hGridU₂, hNonspan₂⟩ :=
    exists_nearWallRod_axisPadding A R₁ other (gridPhase other) mesh C hMesh hA₁
      (by simpa only [(hSame₁ other hOtherHelper).1] using (hWall other).1)
      (by simpa only [(hSame₁ other hOtherHelper).2] using (hWall other).2)
      (by simpa only [(hSame₁ other hOtherHelper).1, (hSame₁ other hOtherHelper).2] using hFar other hOtherTarget)
  let R₂ := R₁.axisSlab other l₂ u₂
  have hSame₂ (j : Fin 3) (hj : j ≠ other) : R₂.lower j = R₁.lower j ∧ R₂.upper j = R₁.upper j := by
    simp only [R₂, HalfOpenLatticeBox.axisSlab, Function.update_of_ne hj, and_self]
  have hEnds₂ : R₂.lower other = l₂ ∧ R₂.upper other = u₂ := by
    simp only [R₂, HalfOpenLatticeBox.axisSlab, Function.update_self, and_self]
  have hPeriod₂ : (M : ℤ) ∣ R₂.upper helper - R₂.lower helper := by
    simpa only [(hSame₂ helper hOtherHelper.symm).1, (hSame₂ helper hOtherHelper.symm).2] using hPeriod₁
  have hPositive₂ : FiniteRegionTiling P (extrudedRegion movie time height (R₂.finsetCells \ R₁.finsetCells)) := by
    apply extruded_axisSlab_positive_rodPadding M p (fill M hM) R₁ movie time height other helper l₂ u₂ hOtherHelper.symm
      (hA₁ other).2.1 (hEnds₂.1 ▸ (hR₂ other).1) (hEnds₂.2 ▸ (hR₂ other).2.2)
      (hLower₂.imp id fun h => (Int.ofNat_le.mpr hp).trans h)
      (hUpper₂.imp id fun h => (Int.ofNat_le.mpr hp).trans h) _ (hp.trans hHeight) hMovie hPeriod₁
    intro j _
    have h := hR₁ j
    change R₁.lower j ≤ R.lower j ∧ R.lower j ≤ R.upper j ∧ R.upper j ≤ R₁.upper j at h
    have hy := hWidth j
    have hP := Int.ofNat_le.mpr hp
    change R₁.upper j - R₁.lower j ≥ (p : ℤ)
    omega
  have hTarget : R₂.lower target = R.lower target ∧ R₂.upper target = R.upper target :=
    ⟨(hSame₂ target hOtherTarget.symm).1.trans (hSame₁ target hHelperTarget.symm).1,
      (hSame₂ target hOtherTarget.symm).2.trans (hSame₁ target hHelperTarget.symm).2⟩
  have hWidth₂ (j : Fin 3) (_ : j ≠ target) : (q : ℤ) ≤ R₂.upper j - R₂.lower j := by
    have h₁ := hR₁ j
    have h₂ := hR₂ j
    change R₁.lower j ≤ R.lower j ∧ R.lower j ≤ R.upper j ∧ R.upper j ≤ R₁.upper j at h₁
    change R₂.lower j ≤ R₁.lower j ∧ R₁.lower j ≤ R₁.upper j ∧ R₁.upper j ≤ R₂.upper j at h₂
    have hw := hWidth j
    have hq' := Int.ofNat_le.mpr hq
    change R₂.upper j - R₂.lower j ≥ (q : ℤ)
    omega
  let step : ℕ := (M : ℕ) * (C + 1)
  have hStep : 0 < step := Nat.mul_pos M.pos (by omega)
  have hStepC : C + (M : ℕ) ≤ step := by
    have h := Nat.le_mul_of_pos_left C M.pos
    dsimp only [step]
    rw [Nat.mul_add, Nat.mul_one]
    omega
  have hWidth₂p (j : Fin 3) (_ : j ≠ target) : (p : ℤ) ≤ R₂.upper j - R₂.lower j := by
    have h₁ := hR₁ j
    have h₂ := hR₂ j
    have hw := hWidth j
    have hp' := Int.ofNat_le.mpr hp
    change R₁.lower j ≤ R.lower j ∧ R.lower j ≤ R.upper j ∧ R.upper j ≤ R₁.upper j at h₁
    change R₂.lower j ≤ R₁.lower j ∧ R₁.lower j ≤ R₁.upper j ∧ R₁.upper j ≤ R₂.upper j at h₂
    omega
  obtain ⟨Rₐ, hRₐ, hAₐ, hGapLₐ, hGapUₐ, hWallLₐ, hWallUₐ, hTangₐ, hGrowthₐ, hPositiveₐ⟩ :=
    exists_nearPhaseCutPadding M p (fill M hM) A R₂ movie target helper time height start finish (q + (M : ℕ)) capDepth
      hHelperTarget hA₂ hWidth₂p (hp.trans hHeight) hMovie hPeriod₂
      (by rw [hTarget.1]; exact (hWall target).1.imp_right ((Int.ofNat_le.mpr hp).trans ·))
      (by rw [hTarget.2]; exact (hWall target).2.imp_right ((Int.ofNat_le.mpr hp).trans ·))
      hStart hFinish hDepthL hDepthU
  have hPeriodₐ : (M : ℤ) ∣ Rₐ.upper helper - Rₐ.lower helper := by
    rwa [(hTangₐ helper hHelperTarget).1, (hTangₐ helper hHelperTarget).2]
  have hWidthₐp (j : Fin 3) (hj : j ≠ target) : (p : ℤ) ≤ Rₐ.upper j - Rₐ.lower j := by
    rw [(hTangₐ j hj).1, (hTangₐ j hj).2]
    exact hWidth₂p j hj
  obtain ⟨R₃, hR₃, hA₃, hMeetL₃, hMeetU₃, hGapL₃, hGapU₃, hCL₃, hCU₃, hTang₃, hGrowth₃, hPositive₃⟩ :=
    exists_windowEnteringContinuingBox M p (fill M hM) A Rₐ movie target helper time height start finish
      step (q + (M : ℕ)) capDepth hHelperTarget hAₐ hWidthₐp (hp.trans hHeight) hMovie hPeriodₐ
      hStep (by omega) (by omega) hStart hFinish hWideWindow
      hGapLₐ hGapUₐ
      hDepthL hDepthU
  have hPeriod₃ : (M : ℤ) ∣ R₃.upper helper - R₃.lower helper := by
    rwa [(hTang₃ helper hHelperTarget).1, (hTang₃ helper hHelperTarget).2]
  have hWidth₃ (j : Fin 3) (hj : j ≠ target) : (q : ℤ) ≤ R₃.upper j - R₃.lower j := by
    rw [(hTang₃ j hj).1, (hTang₃ j hj).2, (hTangₐ j hj).1, (hTangₐ j hj).2]
    exact hWidth₂ j hj
  obtain ⟨E, hEA, hR₃E, heLo, heUp, hCapL, hCapU, hTang, hTargetGrowth, hPositive₄⟩ :=
    align M hM A R₃ movie target helper time height start finish phase hHelperTarget.symm hMovie (hq.trans hHeight)
      hPeriod₃ hWidth₃ hA₃ hStart hFinish hWindow hPhaseL hPhaseU hMeetL₃ hMeetU₃ hGapL₃ hGapU₃
  have hNest : R.IsNestedIn E := by
    intro j
    exact ⟨(hR₃E j).1.trans ((hR₃ j).1.trans ((hRₐ j).1.trans ((hR₂ j).1.trans (hR₁ j).1))),
      (hRA j).2.1, (hR₁ j).2.2.trans ((hR₂ j).2.2.trans ((hRₐ j).2.2.trans
        ((hR₃ j).2.2.trans (hR₃E j).2.2)))⟩
  have hMeetL : E.lower target < finish := (hR₃E target).1.trans_lt hMeetL₃
  have hMeetU : start < E.upper target := hMeetU₃.trans_le (hR₃E target).2.2
  have hLowerWall (h : E.lower target < start) : E.lower target = A.lower target := by
    have h₃ := hCapL h
    have hₐ := hCL₃ (by rw [← h₃]; exact h)
    exact h₃.trans (hₐ.trans (hWallLₐ (by rw [← hₐ, ← h₃]; exact h)))
  have hUpperWall (h : finish < E.upper target) : E.upper target = A.upper target := by
    have h₃ := hCapU h
    have hₐ := hCU₃ (by rw [← h₃]; exact h)
    exact h₃.trans (hₐ.trans (hWallUₐ (by rw [← hₐ, ← h₃]; exact h)))
  refine ⟨E, hNest, hEA, heLo, heUp, ?_, ?_, ?_, ?_, ?_, ?_, hMeetL, hMeetU⟩
  · by_cases h : E.lower target < start
    · exact Or.inr ⟨(hLowerWall h).le, hMeetU.le⟩
    · exact Or.inl (Or.inr (by omega))
  · by_cases h : finish < E.upper target
    · exact Or.inr ⟨hMeetL.le, (hUpperWall h).ge⟩
    · exact Or.inl (Or.inl (by omega))
  · simpa only [(hTang helper hHelperTarget).1, (hTang helper hHelperTarget).2] using hPeriod₃
  · intro j hj
    rw [(hTang j hj).1, (hTang j hj).2, (hTang₃ j hj).1, (hTang₃ j hj).2, (hTangₐ j hj).1, (hTangₐ j hj).2]
    rcases hCover j hj with h | h
    · subst j
      rw [(hSame₂ helper hOtherHelper.symm).1, (hSame₂ helper hOtherHelper.symm).2, hEnds₁.1, hEnds₁.2]
      rw [if_neg hhLo.ne'] at hPhaseL₁
      rw [if_neg hhUp.ne] at hPhaseU₁
      have hm := Int.natCast_pos.mpr hMesh
      have hPadMesh : (mesh : ℤ) ≤ ((C + mesh : ℕ) : ℤ) := by push_cast; omega
      exact ⟨wallTrimmedGridCuts_mem_of_interior _ _ _ _ _ hPhaseL₁.1 hPhaseL₁.2.1
          (hPadMesh.trans hPhaseL₁.2.2),
        wallTrimmedGridCuts_mem_of_interior _ _ _ _ _ hPhaseU₁.1
          (hPadMesh.trans hPhaseU₁.2.2) hPhaseU₁.2.1,
        Or.inl (by omega)⟩
    · subst j
      rw [hEnds₂.1, hEnds₂.2]
      exact ⟨hGridL₂, hGridU₂, hNonspan₂⟩
  · intro j
    by_cases hj : j = target
    · subst j
      have hg := hTargetGrowth target
      have he := hGrowth₃ target
      have ha := hGrowthₐ target
      rw [hTarget.1, hTarget.2] at ha
      have hq' := Int.ofNat_le.mpr hq
      have hm' := Int.ofNat_le.mpr hMeshSize
      change R.lower target - E.lower target < ((C + 3 * mesh + 2 * capDepth + (C + (M : ℕ)) + step : ℕ) : ℤ) ∧
        E.upper target - R.upper target < ((C + 3 * mesh + 2 * capDepth + (C + (M : ℕ)) + step : ℕ) : ℤ)
      push_cast at he ha hg ⊢
      omega
    · rw [(hTang j hj).1, (hTang j hj).2, (hTang₃ j hj).1, (hTang₃ j hj).2, (hTangₐ j hj).1, (hTangₐ j hj).2]
      rcases hCover j hj with h | h
      · subst j
        rw [(hSame₂ helper hOtherHelper.symm).1, (hSame₂ helper hOtherHelper.symm).2, hEnds₁.1, hEnds₁.2]
        have hb : C + mesh + mesh ≤ C + 3 * mesh + 2 * capDepth + (C + (M : ℕ)) + (M : ℕ) * (C + 1) := by omega
        exact ⟨hGrowthL₁.trans_le (Int.ofNat_le.mpr hb), hGrowthU₁.trans_le (Int.ofNat_le.mpr hb)⟩
      · subst j
        rw [hEnds₂.1, hEnds₂.2]
        rw [(hSame₁ other hOtherHelper).1] at hGrowthL₂
        rw [(hSame₁ other hOtherHelper).2] at hGrowthU₂
        have hb : C + 3 * mesh ≤ C + 3 * mesh + 2 * capDepth + (C + (M : ℕ)) + (M : ℕ) * (C + 1) := by omega
        exact ⟨hGrowthL₂.trans_le (Int.ofNat_le.mpr hb), hGrowthU₂.trans_le (Int.ofNat_le.mpr hb)⟩
  · exact extruded_rodPadding_union movie time height
      (((hR₁.finsetCells_subset.trans hR₂.finsetCells_subset).trans hRₐ.finsetCells_subset).trans
        hR₃.finsetCells_subset) hR₃E.finsetCells_subset
      (extruded_rodPadding_union movie time height
        ((hR₁.finsetCells_subset.trans hR₂.finsetCells_subset).trans hRₐ.finsetCells_subset)
        hR₃.finsetCells_subset
        (extruded_rodPadding_union movie time height (hR₁.finsetCells_subset.trans hR₂.finsetCells_subset)
          hRₐ.finsetCells_subset
          (extruded_rodPadding_union movie time height hR₁.finsetCells_subset hR₂.finsetCells_subset hPositive₁ hPositive₂)
          hPositiveₐ) hPositive₃) hPositive₄


end ContinuousRectangleTilings
