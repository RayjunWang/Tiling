import Theorems.RectangleTilingsNativeArmRoof

/-! Restore the native arm sleeves while preserving the far outlet cell. -/

set_option autoImplicit false
set_option maxHeartbeats 3400000
noncomputable section

namespace ContinuousRectangleTilings

open RectilinearNetworkSkeleton

theorem nativeExitArm_endpoints_mem_rawLevels
    (a : Site 3) (s : Fin 3 → Bool) (f L : Fin 3 → ℕ) (axis : Fin 3) (hAxis : axis ≠ 2) (j : Fin 3) :
    (nativeExitArm a s f L axis).lower j ∈ nativeRawPhysicalLevels a s f L j ∧
      (nativeExitArm a s f L axis).upper j ∈ nativeRawPhysicalLevels a s f L j := by
  let lo : ℤ := if j = axis then (if axis = 0 then (f 0 : ℤ) else L 1) else 0
  let hi : ℤ := if j = axis then (openCornerReach f L axis : ℤ) else f j
  have hKind (k : Fin 3) (hk : k ≠ 2) : k = 0 ∨ k = 1 := by fin_cases k <;> simp_all
  have hl : lo ∈ ({0, (f j : ℤ), (L j : ℤ), (openCornerReach f L j : ℤ)} : Finset ℤ) := by
    by_cases h : j = axis
    · subst j
      rcases hKind axis hAxis with he | he <;> subst axis <;> simp [lo]
    · simp [lo, h]
  have hu : hi ∈ ({0, (f j : ℤ), (L j : ℤ), (openCornerReach f L j : ℤ)} : Finset ℤ) := by
    by_cases h : j = axis
    · subst j
      simp [hi]
    · simp [hi, h]
  have hL : physicalChartCut a s j lo ∈ nativeRawPhysicalLevels a s f L j := Finset.mem_image_of_mem _ hl
  have hU : physicalChartCut a s j hi ∈ nativeRawPhysicalLevels a s f L j := Finset.mem_image_of_mem _ hu
  cases hs : s j
  · simpa [nativeExitArm, openCornerBox, physicalChartCut, hs, lo, hi] using And.intro hL hU
  · simpa [nativeExitArm, openCornerBox, physicalChartCut, hs, lo, hi] using And.intro hU hL

/-- The fat chart and marked emitting cell survive restoring the
actual lateral sleeves of both original F/G arms. All interfaces are
derived from the common native cut grid and the literal roof sites. -/
theorem exists_restoredNativeLandingChart {I J : Type} [Fintype I] [Fintype J]
    (banned : Fin 3 → Finset ℤ) {T pad minSpan turnMargin extra : ℕ}
    (mode : OpenCornerExteriorMode) (F : HalfOpenLatticeBox 3) (f L : Fin 3 → ℕ)
    (s : Fin 3 → Bool) (axis : I → Fin 3) (cut : I → ℤ)
    (X : ∀ t, FixedApertureBentExit J banned T pad minSpan turnMargin extra F f L s (axis t) (cut t))
    (lo hi : Site 3) (wing : ℕ) (level : ℤ) (fat : ℕ)
    (hFat : 0 < fat) (hT : fat ≤ T) (hPad : fat ≤ pad)
    (hf : fat ≤ f 1) (hfL : f 0 + fat ≤ L 0)
    (hL : ∀ j, f j ≤ L j) (hLo : ∀ j, lo j ≤ 0)
    (hHi : ∀ j, (openCornerReach f L j : ℤ) + 1 ≤ hi j)
    (hTurn : ∀ t, (openCornerReach f L (openCornerTurnAxis (axis t)) : ℤ) ≤ cut t)
    (hLevel : if s 2 then level ≤ openCornerAnchor F s 2 - 1 - (f 2 : ℤ)
      else openCornerAnchor F s 2 + (f 2 : ℤ) < level)
    (hAxisInj : Function.Injective axis) (hTag : ∀ j, mode.hasExit j ↔ ∃ t, axis t = j) :
    let a := openCornerAnchor F s
    let R := openCornerBox a s lo hi
    let boxes := nativeLandingChartBoxes mode F R f L s axis (fun t => (X t).native)
      (fun t => (X t).far) wing level
    let levels := bentTrackChartLevels R boxes
    let full (j : Fin 3) := levels j ∪ nativeRawPhysicalLevels a s f L j
    let U := cohortCommonExterior R Finset.univ boxes
    ∀ C : ExteriorFatChart fat U,
      (∀ v, (C.cell v).IsGridCell levels) →
      (∀ j x y, x ∈ full j → y ∈ full j → x < y → (fat : ℤ) ≤ y - x) →
      let sleeve (t : I) := (nativeExitArm a s f L (axis t)).finsetCells \ (X t).native.literalArmCore.finsetCells
      ∃ D : ExteriorFatChart fat (U ∪ Finset.univ.biUnion sleeve),
        D.count ≤ C.count + 27 * Fintype.card I ∧
        ∀ v : Fin C.count, ∃ w, D.cell w = C.cell v := by
  classical
  intro a R boxes levels full U C hGrid hGap sleeve
  let arm (t : I) := nativeExitArm a s f L (axis t)
  let core (t : I) := (X t).native.literalArmCore
  have hAxis' (t : I) : axis t ≠ 2 :=
    OpenCornerExteriorMode.hasExit_ne_vertical ((hTag (axis t)).mpr ⟨t, rfl⟩)
  have hShell (t : I) : StraightCorridorShell (arm t) (core t) (axis t) (fat : ℤ) :=
    (X t).literalArmShell fat (hAxis' t) hT hPad hf hfL
  have hOldDis (t : I) : Disjoint U (arm t).finsetCells := by
    apply Finset.disjoint_left.mpr
    intro x hx hxArm
    change x ∈ (U : Set (Site 3)) at hx
    rw [show (U : Set (Site 3)) = _ from nativeLandingChart_remove_exact mode F R f L s axis
      (fun t => (X t).native) (fun t => (X t).far) wing level, nativeBentChart_remove_exact] at hx
    apply hx.1.2
    left
    change x ∈ mode.nativeObstacle a s f L
    rw [mode.nativeObstacle_eq_terminals_union_arms a s f L hL axis hTag]
    exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨t, Finset.mem_univ _, hxArm⟩)
  have hArms (t : I) (j : Fin 3) : (arm t).lower j ∈ full j ∧ (arm t).upper j ∈ full j := by
    have h := nativeExitArm_endpoints_mem_rawLevels a s f L (axis t) (hAxis' t) j
    exact ⟨Finset.mem_union_right _ h.1, Finset.mem_union_right _ h.2⟩
  have hCores (t : I) (j : Fin 3) : (core t).lower j ∈ full j ∧ (core t).upper j ∈ full j := by
    by_cases hj : j = axis t
    · subst j
      rw [(hShell t).lower_end, (hShell t).upper_end]
      exact hArms t (axis t)
    · let B := (X t).native.outerLink
      have hEq : (core t).lower j = B.lower j ∧ (core t).upper j = B.upper j := by
        cases hs : s j <;> simp [core, B, StackedPhysicalExit.literalArmCore, StackedPhysicalExit.outerLink,
          openCornerGridExitLink, openCornerBox, Nat.cast_mul, hj, hs]
      rw [hEq.1, hEq.2]
      let slot : ((Fin 3 ⊕ (I × Fin 4)) ⊕ (I × Bool)) := Sum.inl (Sum.inr (t, 0))
      have he : boxes slot = B := rfl
      have hEnd (x : ℤ) (hx : x ∈ ({B.lower j, B.upper j} : Finset ℤ)) : x ∈ full j := by
        apply Finset.mem_union_left
        apply Finset.mem_insert_of_mem
        apply Finset.mem_insert_of_mem
        exact Finset.mem_biUnion.mpr ⟨slot, Finset.mem_univ _, he.symm ▸ hx⟩
      exact ⟨hEnd _ (Finset.mem_insert_self _ _), hEnd _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))⟩
  apply C.attach_corridorSleeves hFat arm core axis hShell hOldDis
    (fun t u hne => nativeExitArms_disjoint a s f L hL (hAxis' t) (hAxis' u) (hAxisInj.ne hne))
    full (fun v j => ⟨Finset.mem_union_left _ (hGrid v j).1, Finset.mem_union_left _ (hGrid v j).2.1⟩)
    hArms hCores hGap
  intro t
  obtain ⟨x, hx, hStep⟩ := nativeExitArm_roofSample (hAxis' t) (Int.natCast_pos.mpr hFat) (hShell t)
  refine ⟨x, hx, nativeArmRoofOutward a s f x, ?_, hStep⟩
  exact nativeExitArm_roof_mem_landingExterior banned mode F f L s axis cut X lo hi wing level
    hAxis' hL hLo hHi hTurn hLevel t x hx.1

end ContinuousRectangleTilings
