import Theorems.RectangleTilingsWideLandingChartWindows
import Theorems.RectangleTilingsRestoredPositiveNativeLanding
import Theorems.RectangleTilingsNativeRestoredPartition

/-! Build the rounded literal native node and its positive projected receiver. -/
set_option autoImplicit false
set_option maxHeartbeats 6200000
set_option maxRecDepth 17000
noncomputable section

namespace ContinuousRectangleTilings

open RectilinearNetworkSkeleton

/-- Choose the physical enclosure and internal delivery plane from a
single padded budget. Its local positive complement can emit into
the actual coarse neighboring cell once that cell has been located.
The positive solver uses the unchanged original native arms and
wide periodic continuations. -/
theorem TwoAxisCondition.exists_compiledWideNativeReceiver_three
    {Q : Finset (Box 3)} (hQ : TwoAxisCondition Q) :
    ∃ D : ℕ, 0 < D ∧ ∀ (M : ℕ+) (_hM : ∀ R ∈ Q, ∀ j, (R j : ℕ) ∣ (M : ℕ)),
      D ≤ (M : ℕ) → ∃ minimum : ℕ, 0 < minimum ∧
      ∀ a : ℕ, minimum ≤ a → Nat.ModEq (M : ℕ) a 1 →
      ∃ K aperture clearance : ℕ, 2 ≤ aperture ∧ 0 < clearance ∧
      ∀ gap capDepth : ℕ, clearance ≤ gap → a * M + gap ≤ capDepth →
      ∀ {I J : Type} [Fintype I] [Fintype J] {banned : Fin 3 → Finset ℤ}
        {T pad minSpan turnMargin extra : ℕ} (mode : OpenCornerExteriorMode)
        (F G : HalfOpenLatticeBox 3) (f L : Fin 3 → ℕ) (s : Fin 3 → Bool)
        (axis : I → Fin 3) (cut : I → ℤ)
        (X : ∀ t, FixedApertureBentExit J banned T pad minSpan turnMargin extra F f L s (axis t) (cut t))
        (coarse : I → Site 3) (enlargement landingDepth outerDepth margin : ℕ),
      let anchor := openCornerAnchor F s
      let wing := wideNativeGridWing T enlargement
      let mesh := wideNativeGridScale T enlargement
      let travel := extra + 4 * T + landingDepth
      Fintype.card I ≤ 2 → aperture ≤ T → aperture ≤ pad → 0 < minSpan → 0 < turnMargin →
      (∀ j, aperture ≤ f j ∧ f j + aperture ≤ L j) → (∀ j, F.upper j - F.lower j = (f j : ℤ)) →
      (∀ j, mode.hasExit j ↔ ∃ t, axis t = j) → Function.Injective axis →
      (∀ t, aperture ≤ (X t).native.span) →
      (∀ t, let r := (openCornerReach f L (openCornerTurnAxis (axis t)) : ℤ)
        r + (aperture : ℤ) ≤ cut t ∧ cut t + (X t).turn + 3 * (T : ℤ) ≤ r + extra) →
      (∀ t j, j ≠ (2 : Fin 3) → let r := (openCornerReach f L j : ℤ)
        let z := if j = axis t then r + ((X t).native.span : ℤ) else cut t + ((X t).turn : ℤ)
        r + (aperture : ℤ) + wing ≤ z + (T : ℤ) ∧ z + 2 * (T : ℤ) + wing + aperture ≤ r + extra) →
      (∀ t j, j ≠ (2 : Fin 3) → (X t).far j = wideNativeFineLabel enlargement (coarse t j) ∧ (X t).far j ∉ banned j) →
      (∀ j ≠ (2 : Fin 3), Function.Injective fun t => coarse t j) →
      (∀ j, blockedCohortMeshLabels (Finset.univ : Finset Unit) (fun _ => F) T j ⊆ banned j) →
      0 < margin → a * M + gap ≤ landingDepth → margin ≤ landingDepth → mesh ≤ margin →
      (∀ j ≠ (2 : Fin 3), (margin : ℤ) ≤ (openCornerReach f L j : ℤ) + aperture) →
      (∀ j, openCornerAmbientLo anchor s G j = 0 ∨
        openCornerAmbientLo anchor s G j ≤ -(aperture : ℤ) - (mesh : ℤ)) →
      (∀ j, (openCornerReach f L j : ℤ) + travel + (aperture : ℤ) + (mesh : ℤ) +
        (if j = 2 then (outerDepth : ℤ) else 0) ≤ openCornerAmbientHi anchor s G j) →
      ∃ lo hi : Site 3, ∃ z : ℤ,
        let R := openCornerBox anchor s lo hi
        let plane := physicalChartCut anchor s 2 z
        let land (t : I) := nativeLandingRoom R T wing (X t).far (s 2) plane
        let boxes := nativeLandingChartBoxes mode F R f L s axis (fun t => (X t).native)
          (fun t => (X t).far) wing plane
        let U := cohortCommonExterior R Finset.univ boxes
        let sleeves := Finset.univ.biUnion fun t =>
          (nativeExitArm anchor s f L (axis t)).finsetCells \ (X t).native.literalArmCore.finsetCells
        let free := nativeFreeCornerWindow R (s 2) (margin : ℤ)
        R.IsNestedIn G ∧ (nativeFarReceiver R (s 2) outerDepth).IsNestedIn G ∧
        (∀ j, (mesh : ℤ) ∣ physicalChartCut anchor s j (hi j)) ∧
        (∀ j, lo j = openCornerAmbientLo anchor s G j ∨ (mesh : ℤ) ∣ physicalChartCut anchor s j (lo j)) ∧
        (∀ t j, j ≠ (2 : Fin 3) → R.lower j ≤ (placedGridRoom mesh (coarse t)).lower j ∧
          (placedGridRoom mesh (coarse t)).upper j ≤ R.upper j) ∧
        (∀ t j, j ≠ (2 : Fin 3) → R.lower j + (margin : ℤ) ≤ (land t).lower j ∧
          (land t).upper j + (margin : ℤ) ≤ R.upper j) ∧
        (T : ℤ) ∣ plane ∧ R.lower 2 < plane ∧ plane < R.upper 2 ∧
        (∀ j ≠ (2 : Fin 3), free.lower j = R.lower j ∧ free.upper j = R.lower j + (margin : ℤ)) ∧
        U ∪ sleeves = R.finsetCells \ (mode.nativeTerminals anchor s f L ∪
          Finset.univ.biUnion (fun t => (X t).nativePathCore R wing plane)) ∧
        ∀ receiver : HalfOpenLatticeBox 3,
        (∀ j ≠ (2 : Fin 3), (((((32 * 32) ^ 3 + 54) * projectedOutletWindowWidth M a K gap : ℕ) : ℤ)) <
          min (free.upper j) (receiver.upper j) - max (free.lower j) (receiver.lower j)) →
        ∃ Y : ExteriorReceiver Q M a K gap R,
          Y.axis = 2 ∧ Y.reflected = s 2 ∧ Y.height = capDepth ∧
          (∀ j ≠ (2 : Fin 3), receiver.lower j ≤ Y.frame.frame.box.lower j ∧
            Y.frame.frame.box.upper j ≤ receiver.upper j) ∧
          FiniteRegionTiling Q ((U ∪ sleeves) ∪ Y.output) ∧ finiteRegionCharge Q Y.output = -finiteRegionCharge Q (U ∪ sleeves) := by
  obtain ⟨D, hD, solve⟩ := hQ.exists_positiveRestoredNativeLanding_three
  refine ⟨D, hD, fun M hM hDM => ?_⟩
  obtain ⟨minimum, hMin, solve⟩ := solve M hM hDM
  refine ⟨minimum, hMin, fun a ha haP => ?_⟩
  obtain ⟨K, aperture, clearance, hA, hClear, solve⟩ := solve a ha haP
  refine ⟨K, aperture, clearance, hA, hClear, ?_⟩
  intro gap capDepth hGap hCap I J _ _ banned T pad minSpan turnMargin extra mode F G f L s axis cut X
    coarse enlargement landingDepth outerDepth margin anchor wing mesh travel hCount hT hPad hSpanPos hTurnPos hFL hSize
    hTag hAxisInj hSpan hTurn hLocal hLabel hInj hBlocked hMargin hLandingDepth hMarginDepth hMeshMargin hRes hLo hHi
  have hApos : 0 < aperture := by omega
  have hTpos := hApos.trans_le hT
  have hMeshpos := hTpos.trans_le (wideNativeGridScale_ge T enlargement)
  have hAxis (t : I) : axis t ≠ 2 := OpenCornerExteriorMode.hasExit_ne_vertical ((hTag _).mpr ⟨t, rfl⟩)
  have hFL' (j : Fin 3) : f j ≤ L j := (Nat.le_add_right _ _).trans (hFL j).2
  have hCut (t : I) : (openCornerReach f L (openCornerTurnAxis (axis t)) : ℤ) ≤ cut t := by
    have h := (hTurn t).1
    have hN := Int.natCast_nonneg aperture
    omega
  have hCut0 (t : I) : 0 ≤ cut t := (Int.natCast_nonneg _).trans (hCut t)
  have hSpan0 (t : I) : 0 < (X t).native.span := hApos.trans_le (hSpan t)
  obtain ⟨lo, hi, z, hNest, hOut, hlo, hhi, hHiPhase, hLoPhase, hPlane, hWindow, hFar, hPL, hPU, hDepth⟩ :=
    exists_alignedNativeLandingEnclosure anchor s G f L T mesh aperture extra landingDepth outerDepth
      hTpos hMeshpos hApos hT hLo hHi
  let R := openCornerBox anchor s lo hi
  let p := physicalChartCut anchor s 2 z
  let H := openCornerHull anchor s (openCornerPaddedReach f L extra)
  let before := nativeBeforeLanding R (s 2) p
  let land (t : I) := nativeLandingRoom R T wing (X t).far (s 2) p
  have hlo' (j : Fin 3) : lo j ≤ 0 := by have h := hlo j; omega
  have hHi' (j : Fin 3) : (openCornerReach f L j : ℤ) + (aperture : ℤ) ≤ hi j := by
    have h := hhi j
    have hn := Int.natCast_nonneg travel
    omega
  have hFarBudget (j : Fin 3) : (openCornerReach f L j : ℤ) + extra + 4 * (T : ℤ) + landingDepth + aperture ≤ hi j := by
    have h := hhi j
    push_cast at h
    omega
  have hSpanFit (t : I) : (openCornerReach f L (axis t) : ℤ) + (X t).native.span + 3 * (T : ℤ) + aperture ≤ hi (axis t) := by
    have h := (hLocal t (axis t) (hAxis t)).2
    rw [if_pos rfl] at h
    have h' := hFarBudget (axis t)
    have hw := Int.natCast_nonneg wing
    omega
  have hTurnLo (t : I) : (openCornerReach f L (openCornerTurnAxis (axis t)) : ℤ) + aperture ≤ cut t + (X t).turn := by
    have h := (hTurn t).1
    have ht := Int.natCast_nonneg (X t).turn
    omega
  have hTurnHi (t : I) : cut t + (X t).turn + 3 * (T : ℤ) + aperture ≤ hi (openCornerTurnAxis (axis t)) := by
    have h := (hTurn t).2
    have hi := hFarBudget (openCornerTurnAxis (axis t))
    omega
  have hz : (f 2 : ℤ) < z := by
    have hL := Int.ofNat_le.mpr (hFL' 2)
    have h : (openCornerPaddedReach f L extra 2 : ℤ) = L 2 := by simp [openCornerPaddedReach, openCornerReach]
    omega
  have hSide (t : I) (j : Fin 3) (hj : j ≠ 2) :
      R.lower j + (margin : ℤ) ≤ (land t).lower j ∧ (land t).upper j + (margin : ℤ) ≤ R.upper j := by
    have hm := Int.ofNat_le.mpr hMarginDepth
    have h := hFarBudget j
    exact (X t).wideLanding_tangentMargins lo hi wing aperture margin p (hAxis t) hlo' j hj
      (hRes j hj) (by omega) (hLocal t j hj).1 (hLocal t j hj).2
  have hLandWin (t : I) (j : Fin 3) (hj : j ≠ 2) :
      let orient (x : ℤ) := if s j then anchor j - x else x - anchor j
      nativeMeshWindow hi f L aperture j (orient ((land t).lower j)) ∧
        nativeMeshWindow hi f L aperture j (orient ((land t).upper j)) :=
    (X t).landingWindow_of_outward_budget (hAxis t) R hi wing aperture p j hj (hLocal t j hj).1
      ((hLocal t j hj).2.trans (by have h := hFarBudget j; omega))
  have hLabel' (t : I) (j : Fin 3) (hj : j ≠ 2) := (hLabel t j hj).1
  have hOuter (t : I) := nativeWideGridOuterRoom_tangentFit R T enlargement (X t).far (coarse t) (s 2) p
    (hLabel' t) (fun j hj => by
      have h := hSide t j hj
      have hm : (wideNativeGridScale T enlargement : ℤ) ≤ margin := Int.ofNat_le.mpr hMeshMargin
      change _ ≤ (land t).lower j ∧ (land t).upper j + _ ≤ _
      exact ⟨by omega, by omega⟩)
  have hOld := nativeBentChartBoxes_nested_paddedHull banned mode F f L s axis cut X hTpos hTurnPos
    hAxis hFL' hSpan0 hCut0 (fun t => (hTurn t).2)
  have hPadded (j : Fin 3) (hj : j ≠ 2) : (openCornerPaddedReach f L extra j : ℤ) ≤ hi j := by
    simp only [openCornerPaddedReach, if_neg hj, Nat.cast_add]
    have h := hFarBudget j
    omega
  obtain ⟨hRoom, hNormalDepth⟩ := nativeBeforeLanding_deliveries_of_paddedReach mode F f L s axis cut X lo hi z
    hTpos hTurnPos hAxis hFL' hSpan0 hCut0 (fun t => (hTurn t).2) hlo' hPadded hFar
  have hHull : H.IsNestedIn before := by
    intro j
    have h := hlo' j
    have hr := Int.natCast_nonneg (openCornerPaddedReach f L extra j)
    by_cases hj : j = 2
    · subst j
      cases hs : s 2 <;> simp [H, before, R, p, nativeBeforeLanding, openCornerHull,
        HalfOpenLatticeBox.axisSlab, openCornerBox, physicalChartCut, hs] <;> omega
    · have hh := hPadded j hj
      cases hs : s j <;> simp [H, before, R, nativeBeforeLanding, openCornerHull,
        HalfOpenLatticeBox.axisSlab, Function.update_of_ne hj, openCornerBox, hs] <;> omega
  have hLast := nativeLandingLevels_farDepth mode F R f L s axis (fun t => (X t).native) (fun t => (X t).far)
    wing p (a * M + gap) hPL.le hPU.le (by
      have h := Int.ofNat_le.mpr hLandingDepth
      have hn := Int.natCast_nonneg T
      change (landingDepth : ℤ) + T ≤ if s 2 then p - R.lower 2 else R.upper 2 - p at hDepth
      omega) (fun t j => ⟨(hHull j).1.trans (hOld t j).1, (hOld t j).2.1,
        (hOld t j).2.2.trans (hHull j).2.2⟩) hRoom
  have hBand := nativeLanding_old_band_of_paddedReach banned mode F f L s axis cut X
    hTpos hTurnPos hAxis hFL' hSpan0 hCut0 (fun t => (hTurn t).2) z
    (by have hn := Int.natCast_nonneg T; omega)
  have hSide' (t : I) (j : Fin 3) (hj : j ≠ 2) : R.lower j < (land t).lower j ∧ (land t).upper j < R.upper j := by
    have h := hSide t j hj
    have hm := Int.natCast_pos.mpr hMargin
    omega
  have hStrict := nativeLandingChart_strict_outward_x mode F R H f L s axis (fun t => (X t).native)
    (fun t => (X t).far) wing p (by
      have h := hFarBudget 0
      cases hs : s 0 <;> simp [H, R, openCornerHull, openCornerBox, openCornerPaddedReach, hs] <;> omega)
    hOld (fun t => hSide' t 0 (by decide))
  obtain ⟨hPrivate, hLandSep⟩ := wideLandingFamily_private R T enlargement (fun t => (X t).far) coarse (s 2) p
    hTpos hLabel' hInj
  have hSafe := nativeDeliveryCollars_clear_of_private_labels before F mode f L s axis cut X
    hTpos hFL' hAxis hCut hSize hBlocked (fun t j hj => (hLabel t j hj).2) hPrivate
  have hFreeW (j : Fin 3) (hj : j ≠ 2) : R.lower j + (margin : ℤ) ≤ R.upper j := by
    have h := hFarBudget j
    have h' := hlo' j
    have hm := Int.ofNat_le.mpr hMarginDepth
    have hn := Int.natCast_nonneg (openCornerReach f L j)
    have he : R.upper j - R.lower j = hi j - lo j := openCornerBox_width anchor s lo hi j
    omega
  obtain ⟨hFreeNest, hFreePos, hFreeFace, hFreeCorners, hFree⟩ := nativeFreeCornerWindow_geometry mode F R f L s axis
    (fun t => (X t).native) (fun t => (X t).far) wing p margin (Int.natCast_pos.mpr hMargin) hFreeW hPL hPU hBand
    (fun t => (hSide t 0 (by decide)).1)
  have hExact := nativeLanding_restored_eq_sdiff banned mode F f L s axis cut X lo hi wing z aperture
    hTpos hT hPad (hFL 1).1 (hFL 0).2 hFL' hlo'
    (fun j => (le_add_of_nonneg_right (Int.natCast_nonneg aperture)).trans (hHi' j)) hz.le hAxisInj hTag
    (fun t => (hSafe t).mono_right Set.subset_union_left)
  refine ⟨lo, hi, z, hNest, hOut, hHiPhase, hLoPhase, hOuter, hSide, hPlane, hPL, hPU, hFreeCorners, hExact, ?_⟩
  intro receiver hOverlap
  refine solve gap capDepth hGap hCap banned T pad minSpan turnMargin extra mode F f L s axis cut X lo hi wing z
    hCount hT hPad hSpanPos hTag hAxisInj hlo (fun j => (hFL j).1) (fun j => (hFL j).2) hHi'
    hSpan hSpanFit hTurnLo hTurnHi hCut hz (wideNativeGridWing_period enlargement (dvd_refl T))
    hPlane hWindow hLandWin ?_ hStrict hBand hPL hPU hSide' hLandSep hRoom hNormalDepth hSafe
    (fun _ _ hn => ⟨0, by decide, fun h => hn (hPrivate 0 (by decide) h)⟩)
    (nativeFreeCornerWindow R (s 2) margin) receiver hFreeNest hFreePos hFreeFace (fun x hx _ => hFree hx) hOverlap
  intro j x hx
  by_cases hj : j = 2
  · subst j
    simpa only [if_true] using hLast x hx
  · simp only [if_neg hj, Nat.cast_zero]
    split <;> omega

end ContinuousRectangleTilings
