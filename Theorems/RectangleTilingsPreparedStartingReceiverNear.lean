import Theorems.RectangleTilingsChosenStartingReceiverWithSlack
import Theorems.RectangleTilingsStartingLandingPlacementNear
import Theorems.RectangleTilingsStartingNativePartition

/-! An actual prepared starting receiver on the common wide native grid. -/
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
noncomputable section

namespace ContinuousRectangleTilings

open RectilinearNetworkSkeleton

/-- Round the native enclosure and choose the three starting collar offsets
from its actual endpoint atlas. The projected receiver respects an arbitrarily
larger common grid aperture and the eventual receiving cell of that grid. -/
theorem TwoAxisCondition.exists_preparedStartingReceiver_bounded_with_padded_budget_three
    {Q : Finset (Box 3)} (hQ : TwoAxisCondition Q) :
    ∃ D : ℕ, 0 < D ∧ ∀ (M : ℕ+) (_hM : ∀ R ∈ Q, ∀ j, (R j : ℕ) ∣ (M : ℕ)),
      D ≤ (M : ℕ) → ∃ minimum periodicFat : ℕ, 0 < minimum ∧
      ∀ a : ℕ, minimum ≤ a → Nat.ModEq (M : ℕ) a 1 →
      ∃ K fat clear : ℕ, 0 < fat ∧ 0 < clear ∧
      ∀ gap height : ℕ, clear ≤ gap → a * M + gap ≤ height →
      ∀ {J : Type} [Fintype J] {banned : Fin 3 → Finset ℤ}
        {T pad minSpan turnMargin extra : ℕ} {F : HalfOpenLatticeBox 3} {f L : Fin 3 → ℕ}
        {s : Fin 3 → Bool} {cut : ℤ}
        (X : FixedApertureBentExit J banned T pad minSpan turnMargin extra F f L s 1 cut)
        (G : HalfOpenLatticeBox 3) (coarse : Site 3) (enlargement aperture landingDepth outerDepth margin : ℕ)
        (need : Fin 3 → ℕ) (slack : ℕ),
      let anchor := openCornerAnchor F s
      let wing := wideNativeGridWing T enlargement
      let mesh := wideNativeGridScale T enlargement
      let travel := extra + 4 * T + landingDepth
      fat ≤ aperture → aperture ≤ T → aperture ≤ pad → 0 < turnMargin →
      (∀ j, aperture ≤ f j ∧ periodicFat ≤ f j ∧ periodicFat ≤ need j) →
      (∀ j, f j + need j + endpointAvoidanceWidth 24 M fat + (aperture + slack) ≤ L j) →
      (∀ j, F.upper j - F.lower j = (f j : ℤ)) → aperture ≤ X.native.span →
      ((openCornerReach f L 0 : ℤ) + (aperture : ℤ) ≤ cut ∧
        cut + X.turn + 3 * (T : ℤ) ≤ (openCornerReach f L 0 : ℤ) + extra) →
      (∀ j ≠ (2 : Fin 3), X.far j = wideNativeFineLabel enlargement (coarse j) ∧ X.far j ∉ banned j) →
      (∀ j, blockedCohortMeshLabels (Finset.univ : Finset Unit) (fun _ => F) T j ⊆ banned j) →
      0 < margin → a * M + gap ≤ landingDepth → margin ≤ landingDepth → mesh ≤ margin →
      (∀ j ≠ (2 : Fin 3), (margin : ℤ) ≤ (openCornerReach f L j : ℤ) + aperture) →
      (∀ j ≠ (2 : Fin 3), let r := (openCornerReach f L j : ℤ)
        let x := if j = (1 : Fin 3) then r + (X.native.span : ℤ) else cut + (X.turn : ℤ)
        r + (aperture : ℤ) + wing ≤ x + (T : ℤ) ∧ x + 2 * (T : ℤ) + wing + aperture ≤ r + extra) →
      (∀ j, openCornerAmbientLo anchor s G j = 0 ∨ openCornerAmbientLo anchor s G j ≤ -(aperture : ℤ) - (mesh : ℤ)) →
      (∀ j, (openCornerReach f L j : ℤ) + (travel : ℤ) + (aperture : ℤ) + (mesh : ℤ) +
        (if j = 2 then (outerDepth : ℤ) else 0) ≤ openCornerAmbientHi anchor s G j) →
      ∃ lo hi : Site 3, ∃ z : ℤ, ∃ w u : Fin 2 → ℕ,
        let R := openCornerBox anchor s lo hi
        let plane := physicalChartCut anchor s 2 z
        let free := nativeFreeCornerWindow R (s 2) margin
        let C : StartingColumnCollar := ⟨anchor, s, f, L, w, u⟩
        let widths (j : Fin 3) := (![u 0, w 0, w 1] : Fin 3 → ℕ) j
        let plain := nativeLandingChartBoxes .startingParked F R f L s (fun _ : Unit => (1 : Fin 3))
          (fun _ => X.native) (fun _ => X.far) wing plane
        let sleeve := (nativeExitArm anchor s f L 1).finsetCells \ X.native.literalArmCore.finsetCells
        let V := (cohortCommonExterior R Finset.univ plain ∪ sleeve) \ C.directCore
        let land := nativeLandingRoom R T wing X.far (s 2) plane
        let before := nativeBeforeLanding R (s 2) plane
        let old := (OpenCornerExteriorMode.startingParked.nativeObstacle anchor s f L : Set (Site 3)) ∪
          (X.native.bentTrackCells X.far 0 : Set (Site 3))
        R.IsNestedIn G ∧ (nativeFarReceiver R (s 2) outerDepth).IsNestedIn G ∧
        (∀ j, (mesh : ℤ) ∣ physicalChartCut anchor s j (hi j)) ∧
        (∀ j, lo j = openCornerAmbientLo anchor s G j ∨ (mesh : ℤ) ∣ physicalChartCut anchor s j (lo j)) ∧
        (∀ j ≠ (2 : Fin 3), R.lower j ≤ (placedGridRoom mesh coarse).lower j ∧
          (placedGridRoom mesh coarse).upper j ≤ R.upper j) ∧
        (T : ℤ) ∣ plane ∧ R.lower 2 < plane ∧ plane < R.upper 2 ∧
        (∀ j, lo j ≤ 0) ∧ (∀ j, (openCornerReach f L j : ℤ) + 1 ≤ hi j) ∧
        (∀ j, (lo j = 0 ∧ openCornerAmbientLo anchor s G j = 0) ∨ lo j + (aperture : ℤ) ≤ 0) ∧
        (∀ j, R.upper j - R.lower j ≤ (openCornerReach f L j : ℤ) + travel + 2 * (aperture : ℤ) + 2 * mesh) ∧
        (∀ j, (openCornerReach f L j : ℤ) + (travel : ℤ) + (aperture : ℤ) ≤ hi j) ∧
        (∀ j ≠ (2 : Fin 3), R.lower j + (margin : ℤ) ≤ land.lower j ∧
          land.upper j + (margin : ℤ) ≤ R.upper j) ∧
        (∀ x ∈ old, if s 2 then plane + 1 ≤ x 2 else x 2 + 1 < plane) ∧
        (placedGridRoom T X.far).IsNestedIn before ∧
        (T : ℤ) ≤ (nativeDeliveryEnd before T X.far (s 2)).2 - (nativeDeliveryEnd before T X.far (s 2)).1 ∧
        Disjoint (nativeDeliveryCollar before T X.far (s 2)).cells old ∧
        (if s 2 then (landingDepth : ℤ) ≤ plane - R.lower 2 else
          (landingDepth : ℤ) ≤ R.upper 2 - plane) ∧
        u 0 = u 1 ∧ (∀ j, need j ≤ widths j ∧ (M : ℕ) ∣ widths j ∧ f j + widths j + (fat + slack) ≤ L j) ∧
        (∀ j ≠ (2 : Fin 3), free.lower j = R.lower j ∧ free.upper j = R.lower j + (margin : ℤ)) ∧
        V = R.finsetCells \ ((C.original.footprint.finsetCells ∪ C.directBase ∪ C.remainingG) ∪
          X.nativePathCore R wing plane) ∧
        ∀ receiver : HalfOpenLatticeBox 3,
          (∀ j ≠ (2 : Fin 3), (((((22 * 22) ^ 3 + 27) * projectedOutletWindowWidth M a K gap : ℕ) : ℤ)) <
            min (free.upper j) (receiver.upper j) - max (free.lower j) (receiver.lower j)) →
          ∃ Y : ExteriorReceiver Q M a K gap R,
            Y.axis = 2 ∧ Y.reflected = s 2 ∧ Y.height = height ∧
            (∀ j ≠ (2 : Fin 3), receiver.lower j ≤ Y.frame.frame.box.lower j ∧
              Y.frame.frame.box.upper j ≤ receiver.upper j) ∧
            FiniteRegionTiling Q (V ∪ Y.output) ∧ finiteRegionCharge Q Y.output = -finiteRegionCharge Q V := by
  obtain ⟨D, hD, solve⟩ := hQ.exists_chosenStartingReceiver_withSlack_three
  refine ⟨D, hD, fun M hM hDM => ?_⟩
  obtain ⟨minimum, periodicFat, hMin, solve⟩ := solve M hM hDM
  refine ⟨minimum, periodicFat, hMin, fun a ha hPhase => ?_⟩
  obtain ⟨K, fat, clear, hFat, hClear, solve⟩ := solve a ha hPhase
  refine ⟨K, fat, clear, hFat, hClear, ?_⟩
  intro gap height hg hH J _ banned T pad minSpan turnMargin extra F f L s cut X G coarse enlargement
    aperture landingDepth outerDepth margin need slack anchor wing mesh travel hA hFT hPad hTurnPos hF hReserve hSize hSpan
    hTurn hLabel hBlocked hMargin hLandingDepth hMarginDepth hMeshMargin hRes hLocal hNear hHigh
  have hAp := hFat.trans_le hA
  have hApF (j : Fin 3) : aperture ≤ f j ∧ f j + aperture ≤ L j := by
    have h := hReserve j
    exact ⟨(hF j).1, by omega⟩
  obtain ⟨lo, hi, z, hNest, hOut, hHiPhase, hLoPhase, hOuter, hLand, hExactNear, hRWidth, hPaddedBudget, hLo, hHi, hZ, hDepth,
    hPlane, hPL, hPU, hNearSite, hFarSite, hBand, hRoom, hRoomDepth, hSafe, hGrid, hPlainDepth,
    hStrict, hWidth⟩ := X.exists_startingLandingPlacement_bounded_with_padded_budget G coarse enlargement aperture landingDepth outerDepth margin
      hAp hFT hPad hTurnPos hApF hSize hSpan hTurn hLabel hBlocked hMargin hMarginDepth hMeshMargin hRes hLocal hNear hHigh
  have hSmallReserve (j : Fin 3) : f j + need j + endpointAvoidanceWidth 24 M fat + (fat + slack) ≤ L j := by
    have h := hReserve j
    omega
  have hDepth' : z + ((a * M + gap : ℕ) : ℤ) ≤ hi 2 := by
    have hCast := Int.ofNat_le.mpr hLandingDepth
    omega
  let R := openCornerBox anchor s lo hi
  let plane := physicalChartCut anchor s 2 z
  let land := nativeLandingRoom R T wing X.far (s 2) plane
  have hLand' (j : Fin 3) (hj : j ≠ 2) : R.lower j < land.lower j ∧ land.upper j < R.upper j := by
    have h := hLand j hj
    change R.lower j + (margin : ℤ) ≤ land.lower j ∧ land.upper j + (margin : ℤ) ≤ R.upper j at h
    have hm := Int.natCast_pos.mpr hMargin
    exact ⟨by omega, by omega⟩
  obtain ⟨w, u, hSame, hOffsets, hFree, hPositive⟩ := solve gap height hg hH X lo hi wing z need slack margin
    (hAp.trans_le hFT) (hAp.trans_le hSpan) (hA.trans hFT) (hA.trans hPad) (hA.trans (hF 1).1)
    (fun j => ⟨hAp.trans_le (hF j).1, (hF j).2⟩) hSmallReserve hLo hHi hZ hDepth'
    (by have h := hTurn.1; omega) hNearSite hFarSite hBand hPL hPU hLand'
    hRoom hRoomDepth hSafe
    (fun j x y hx hy hxy => (Int.ofNat_le.mpr hA).trans (hGrid j x y hx hy hxy))
    (fun x hx => by
      have h := hPlainDepth x hx
      have hh := Int.ofNat_le.mpr hLandingDepth
      cases hs : s 2 <;> simp only [hs, Bool.false_eq_true, if_false, if_true] at h ⊢ <;>
        exact fun hp => hh.trans (h hp))
    hStrict hMargin hWidth (hLand 0 (by decide)).1
  have hFL (j : Fin 3) : f j ≤ L j := (Nat.le_add_right _ _).trans (hApF j).2
  have hY : f 1 + w 0 ≤ L 1 := by
    have h := (hOffsets 1).2.2
    change f 1 + w 0 + (fat + slack) ≤ L 1 at h
    omega
  have hZ' : f 2 + w 1 ≤ L 2 := by
    have h := (hOffsets 2).2.2
    change f 2 + w 1 + (fat + slack) ≤ L 2 at h
    omega
  have hExact := X.startingNativeExterior_eq_sdiff lo hi wing z fat w u
    (hAp.trans_le hFT) (hA.trans hFT) (hA.trans hPad) (hA.trans (hF 1).1)
    (by have h := (hApF 0).2; omega) hFL hLo (fun j => by have h := hHi j; omega)
    (by have h := Int.ofNat_le.mpr (hFL 2); omega) hY hZ'
    (hSafe.mono_right Set.subset_union_left)
  have hFarDepth : if s 2 then (landingDepth : ℤ) ≤ plane - R.lower 2 else
      (landingDepth : ℤ) ≤ R.upper 2 - plane := by
    cases hs : s 2 <;> simp [R, plane, openCornerBox, physicalChartCut, hs] <;> omega
  exact ⟨lo, hi, z, w, u, hNest, hOut, hHiPhase, hLoPhase, hOuter, hPlane, hPL, hPU, hLo, hHi, hExactNear,
    hRWidth, hPaddedBudget, hLand, hBand, hRoom, hRoomDepth, hSafe, hFarDepth, hSame, hOffsets, hFree, hExact, hPositive⟩


theorem TwoAxisCondition.exists_preparedStartingReceiver_bounded_three
    {Q : Finset (Box 3)} (hQ : TwoAxisCondition Q) :
    ∃ D : ℕ, 0 < D ∧ ∀ (M : ℕ+) (_hM : ∀ R ∈ Q, ∀ j, (R j : ℕ) ∣ (M : ℕ)),
      D ≤ (M : ℕ) → ∃ minimum periodicFat : ℕ, 0 < minimum ∧
      ∀ a : ℕ, minimum ≤ a → Nat.ModEq (M : ℕ) a 1 →
      ∃ K fat clear : ℕ, 0 < fat ∧ 0 < clear ∧
      ∀ gap height : ℕ, clear ≤ gap → a * M + gap ≤ height →
      ∀ {J : Type} [Fintype J] {banned : Fin 3 → Finset ℤ}
        {T pad minSpan turnMargin extra : ℕ} {F : HalfOpenLatticeBox 3} {f L : Fin 3 → ℕ}
        {s : Fin 3 → Bool} {cut : ℤ}
        (X : FixedApertureBentExit J banned T pad minSpan turnMargin extra F f L s 1 cut)
        (G : HalfOpenLatticeBox 3) (coarse : Site 3) (enlargement aperture landingDepth outerDepth margin : ℕ)
        (need : Fin 3 → ℕ) (slack : ℕ),
      let anchor := openCornerAnchor F s
      let wing := wideNativeGridWing T enlargement
      let mesh := wideNativeGridScale T enlargement
      let travel := extra + 4 * T + landingDepth
      fat ≤ aperture → aperture ≤ T → aperture ≤ pad → 0 < turnMargin →
      (∀ j, aperture ≤ f j ∧ periodicFat ≤ f j ∧ periodicFat ≤ need j) →
      (∀ j, f j + need j + endpointAvoidanceWidth 24 M fat + (aperture + slack) ≤ L j) →
      (∀ j, F.upper j - F.lower j = (f j : ℤ)) → aperture ≤ X.native.span →
      ((openCornerReach f L 0 : ℤ) + (aperture : ℤ) ≤ cut ∧
        cut + X.turn + 3 * (T : ℤ) ≤ (openCornerReach f L 0 : ℤ) + extra) →
      (∀ j ≠ (2 : Fin 3), X.far j = wideNativeFineLabel enlargement (coarse j) ∧ X.far j ∉ banned j) →
      (∀ j, blockedCohortMeshLabels (Finset.univ : Finset Unit) (fun _ => F) T j ⊆ banned j) →
      0 < margin → a * M + gap ≤ landingDepth → margin ≤ landingDepth → mesh ≤ margin →
      (∀ j ≠ (2 : Fin 3), (margin : ℤ) ≤ (openCornerReach f L j : ℤ) + aperture) →
      (∀ j ≠ (2 : Fin 3), let r := (openCornerReach f L j : ℤ)
        let x := if j = (1 : Fin 3) then r + (X.native.span : ℤ) else cut + (X.turn : ℤ)
        r + (aperture : ℤ) + wing ≤ x + (T : ℤ) ∧ x + 2 * (T : ℤ) + wing + aperture ≤ r + extra) →
      (∀ j, openCornerAmbientLo anchor s G j = 0 ∨ openCornerAmbientLo anchor s G j ≤ -(aperture : ℤ) - (mesh : ℤ)) →
      (∀ j, (openCornerReach f L j : ℤ) + (travel : ℤ) + (aperture : ℤ) + (mesh : ℤ) +
        (if j = 2 then (outerDepth : ℤ) else 0) ≤ openCornerAmbientHi anchor s G j) →
      ∃ lo hi : Site 3, ∃ z : ℤ, ∃ w u : Fin 2 → ℕ,
        let R := openCornerBox anchor s lo hi
        let plane := physicalChartCut anchor s 2 z
        let free := nativeFreeCornerWindow R (s 2) margin
        let C : StartingColumnCollar := ⟨anchor, s, f, L, w, u⟩
        let widths (j : Fin 3) := (![u 0, w 0, w 1] : Fin 3 → ℕ) j
        let plain := nativeLandingChartBoxes .startingParked F R f L s (fun _ : Unit => (1 : Fin 3))
          (fun _ => X.native) (fun _ => X.far) wing plane
        let sleeve := (nativeExitArm anchor s f L 1).finsetCells \ X.native.literalArmCore.finsetCells
        let V := (cohortCommonExterior R Finset.univ plain ∪ sleeve) \ C.directCore
        let land := nativeLandingRoom R T wing X.far (s 2) plane
        let before := nativeBeforeLanding R (s 2) plane
        let old := (OpenCornerExteriorMode.startingParked.nativeObstacle anchor s f L : Set (Site 3)) ∪
          (X.native.bentTrackCells X.far 0 : Set (Site 3))
        R.IsNestedIn G ∧ (nativeFarReceiver R (s 2) outerDepth).IsNestedIn G ∧
        (∀ j, (mesh : ℤ) ∣ physicalChartCut anchor s j (hi j)) ∧
        (∀ j, lo j = openCornerAmbientLo anchor s G j ∨ (mesh : ℤ) ∣ physicalChartCut anchor s j (lo j)) ∧
        (∀ j ≠ (2 : Fin 3), R.lower j ≤ (placedGridRoom mesh coarse).lower j ∧
          (placedGridRoom mesh coarse).upper j ≤ R.upper j) ∧
        (T : ℤ) ∣ plane ∧ R.lower 2 < plane ∧ plane < R.upper 2 ∧
        (∀ j, lo j ≤ 0) ∧ (∀ j, (openCornerReach f L j : ℤ) + 1 ≤ hi j) ∧
        (∀ j, (lo j = 0 ∧ openCornerAmbientLo anchor s G j = 0) ∨ lo j + (aperture : ℤ) ≤ 0) ∧
        (∀ j, R.upper j - R.lower j ≤ (openCornerReach f L j : ℤ) + travel + 2 * (aperture : ℤ) + 2 * mesh) ∧
        (∀ j ≠ (2 : Fin 3), R.lower j + (margin : ℤ) ≤ land.lower j ∧
          land.upper j + (margin : ℤ) ≤ R.upper j) ∧
        (∀ x ∈ old, if s 2 then plane + 1 ≤ x 2 else x 2 + 1 < plane) ∧
        (placedGridRoom T X.far).IsNestedIn before ∧
        (T : ℤ) ≤ (nativeDeliveryEnd before T X.far (s 2)).2 - (nativeDeliveryEnd before T X.far (s 2)).1 ∧
        Disjoint (nativeDeliveryCollar before T X.far (s 2)).cells old ∧
        (if s 2 then (landingDepth : ℤ) ≤ plane - R.lower 2 else
          (landingDepth : ℤ) ≤ R.upper 2 - plane) ∧
        u 0 = u 1 ∧ (∀ j, need j ≤ widths j ∧ (M : ℕ) ∣ widths j ∧ f j + widths j + (fat + slack) ≤ L j) ∧
        (∀ j ≠ (2 : Fin 3), free.lower j = R.lower j ∧ free.upper j = R.lower j + (margin : ℤ)) ∧
        V = R.finsetCells \ ((C.original.footprint.finsetCells ∪ C.directBase ∪ C.remainingG) ∪
          X.nativePathCore R wing plane) ∧
        ∀ receiver : HalfOpenLatticeBox 3,
          (∀ j ≠ (2 : Fin 3), (((((22 * 22) ^ 3 + 27) * projectedOutletWindowWidth M a K gap : ℕ) : ℤ)) <
            min (free.upper j) (receiver.upper j) - max (free.lower j) (receiver.lower j)) →
          ∃ Y : ExteriorReceiver Q M a K gap R,
            Y.axis = 2 ∧ Y.reflected = s 2 ∧ Y.height = height ∧
            (∀ j ≠ (2 : Fin 3), receiver.lower j ≤ Y.frame.frame.box.lower j ∧
              Y.frame.frame.box.upper j ≤ receiver.upper j) ∧
            FiniteRegionTiling Q (V ∪ Y.output) ∧ finiteRegionCharge Q Y.output = -finiteRegionCharge Q V := by
  obtain ⟨D, hD, solve⟩ := hQ.exists_preparedStartingReceiver_bounded_with_padded_budget_three
  refine ⟨D, hD, fun M hM hDM => ?_⟩
  obtain ⟨minimum, periodicFat, hMin, solve⟩ := solve M hM hDM
  refine ⟨minimum, periodicFat, hMin, fun a ha hPhase => ?_⟩
  obtain ⟨K, fat, clear, hFat, hClear, solve⟩ := solve a ha hPhase
  refine ⟨K, fat, clear, hFat, hClear, ?_⟩
  intro gap height hg hH J _ banned T pad minSpan turnMargin extra F f L s cut X G coarse enlargement
    aperture landingDepth outerDepth margin need slack anchor wing mesh travel hA hFT hPad hTurnPos hF hReserve hSize hSpan
    hTurn hLabel hBlocked hMargin hLandingDepth hMarginDepth hMeshMargin hRes hLocal hNear hHigh
  obtain ⟨lo, hi, z, w, u, hNest, hOut, hHiPhase, hLoPhase, hOuter, hPlane, hPL, hPU, hLo, hHi, hExactNear,
    hRWidth, _, hLand, hBand, hRoom, hRoomDepth, hSafe, hFarDepth, hSame, hOffsets, hFree, hExact, hPositive⟩ :=
      solve gap height hg hH X G coarse enlargement aperture landingDepth outerDepth margin need slack hA hFT hPad
        hTurnPos hF hReserve hSize hSpan hTurn hLabel hBlocked hMargin hLandingDepth hMarginDepth hMeshMargin
        hRes hLocal hNear hHigh
  exact ⟨lo, hi, z, w, u, hNest, hOut, hHiPhase, hLoPhase, hOuter, hPlane, hPL, hPU, hLo, hHi, hExactNear,
    hRWidth, hLand, hBand, hRoom, hRoomDepth, hSafe, hFarDepth, hSame, hOffsets, hFree, hExact, hPositive⟩

/-- Keep the original interface for callers that do not need the enclosure bounds. -/
theorem TwoAxisCondition.exists_preparedStartingReceiver_withSlackAndNear_three
    {Q : Finset (Box 3)} (hQ : TwoAxisCondition Q) :
    ∃ D : ℕ, 0 < D ∧ ∀ (M : ℕ+) (_hM : ∀ R ∈ Q, ∀ j, (R j : ℕ) ∣ (M : ℕ)),
      D ≤ (M : ℕ) → ∃ minimum periodicFat : ℕ, 0 < minimum ∧
      ∀ a : ℕ, minimum ≤ a → Nat.ModEq (M : ℕ) a 1 →
      ∃ K fat clear : ℕ, 0 < fat ∧ 0 < clear ∧
      ∀ gap height : ℕ, clear ≤ gap → a * M + gap ≤ height →
      ∀ {J : Type} [Fintype J] {banned : Fin 3 → Finset ℤ}
        {T pad minSpan turnMargin extra : ℕ} {F : HalfOpenLatticeBox 3} {f L : Fin 3 → ℕ}
        {s : Fin 3 → Bool} {cut : ℤ}
        (X : FixedApertureBentExit J banned T pad minSpan turnMargin extra F f L s 1 cut)
        (G : HalfOpenLatticeBox 3) (coarse : Site 3) (enlargement aperture landingDepth outerDepth margin : ℕ)
        (need : Fin 3 → ℕ) (slack : ℕ),
      let anchor := openCornerAnchor F s
      let wing := wideNativeGridWing T enlargement
      let mesh := wideNativeGridScale T enlargement
      let travel := extra + 4 * T + landingDepth
      fat ≤ aperture → aperture ≤ T → aperture ≤ pad → 0 < turnMargin →
      (∀ j, aperture ≤ f j ∧ periodicFat ≤ f j ∧ periodicFat ≤ need j) →
      (∀ j, f j + need j + endpointAvoidanceWidth 24 M fat + (aperture + slack) ≤ L j) →
      (∀ j, F.upper j - F.lower j = (f j : ℤ)) → aperture ≤ X.native.span →
      ((openCornerReach f L 0 : ℤ) + (aperture : ℤ) ≤ cut ∧
        cut + X.turn + 3 * (T : ℤ) ≤ (openCornerReach f L 0 : ℤ) + extra) →
      (∀ j ≠ (2 : Fin 3), X.far j = wideNativeFineLabel enlargement (coarse j) ∧ X.far j ∉ banned j) →
      (∀ j, blockedCohortMeshLabels (Finset.univ : Finset Unit) (fun _ => F) T j ⊆ banned j) →
      0 < margin → a * M + gap ≤ landingDepth → margin ≤ landingDepth → mesh ≤ margin →
      (∀ j ≠ (2 : Fin 3), (margin : ℤ) ≤ (openCornerReach f L j : ℤ) + aperture) →
      (∀ j ≠ (2 : Fin 3), let r := (openCornerReach f L j : ℤ)
        let x := if j = (1 : Fin 3) then r + (X.native.span : ℤ) else cut + (X.turn : ℤ)
        r + (aperture : ℤ) + wing ≤ x + (T : ℤ) ∧ x + 2 * (T : ℤ) + wing + aperture ≤ r + extra) →
      (∀ j, openCornerAmbientLo anchor s G j = 0 ∨ openCornerAmbientLo anchor s G j ≤ -(aperture : ℤ) - (mesh : ℤ)) →
      (∀ j, (openCornerReach f L j : ℤ) + (travel : ℤ) + (aperture : ℤ) + (mesh : ℤ) +
        (if j = 2 then (outerDepth : ℤ) else 0) ≤ openCornerAmbientHi anchor s G j) →
      ∃ lo hi : Site 3, ∃ z : ℤ, ∃ w u : Fin 2 → ℕ,
        let R := openCornerBox anchor s lo hi
        let plane := physicalChartCut anchor s 2 z
        let free := nativeFreeCornerWindow R (s 2) margin
        let C : StartingColumnCollar := ⟨anchor, s, f, L, w, u⟩
        let widths (j : Fin 3) := (![u 0, w 0, w 1] : Fin 3 → ℕ) j
        let plain := nativeLandingChartBoxes .startingParked F R f L s (fun _ : Unit => (1 : Fin 3))
          (fun _ => X.native) (fun _ => X.far) wing plane
        let sleeve := (nativeExitArm anchor s f L 1).finsetCells \ X.native.literalArmCore.finsetCells
        let V := (cohortCommonExterior R Finset.univ plain ∪ sleeve) \ C.directCore
        R.IsNestedIn G ∧ (nativeFarReceiver R (s 2) outerDepth).IsNestedIn G ∧
        (∀ j, (mesh : ℤ) ∣ physicalChartCut anchor s j (hi j)) ∧
        (∀ j, lo j = openCornerAmbientLo anchor s G j ∨ (mesh : ℤ) ∣ physicalChartCut anchor s j (lo j)) ∧
        (∀ j ≠ (2 : Fin 3), R.lower j ≤ (placedGridRoom mesh coarse).lower j ∧
          (placedGridRoom mesh coarse).upper j ≤ R.upper j) ∧
        (T : ℤ) ∣ plane ∧ R.lower 2 < plane ∧ plane < R.upper 2 ∧
        (∀ j, lo j ≤ 0) ∧ (∀ j, (openCornerReach f L j : ℤ) + 1 ≤ hi j) ∧
        (∀ j, (lo j = 0 ∧ openCornerAmbientLo anchor s G j = 0) ∨ lo j + (aperture : ℤ) ≤ 0) ∧
        u 0 = u 1 ∧ (∀ j, need j ≤ widths j ∧ (M : ℕ) ∣ widths j ∧ f j + widths j + (fat + slack) ≤ L j) ∧
        (∀ j ≠ (2 : Fin 3), free.lower j = R.lower j ∧ free.upper j = R.lower j + (margin : ℤ)) ∧
        V = R.finsetCells \ ((C.original.footprint.finsetCells ∪ C.directBase ∪ C.remainingG) ∪
          X.nativePathCore R wing plane) ∧
        ∀ receiver : HalfOpenLatticeBox 3,
          (∀ j ≠ (2 : Fin 3), (((((22 * 22) ^ 3 + 27) * projectedOutletWindowWidth M a K gap : ℕ) : ℤ)) <
            min (free.upper j) (receiver.upper j) - max (free.lower j) (receiver.lower j)) →
          ∃ Y : ExteriorReceiver Q M a K gap R,
            Y.axis = 2 ∧ Y.reflected = s 2 ∧ Y.height = height ∧
            (∀ j ≠ (2 : Fin 3), receiver.lower j ≤ Y.frame.frame.box.lower j ∧
              Y.frame.frame.box.upper j ≤ receiver.upper j) ∧
            FiniteRegionTiling Q (V ∪ Y.output) ∧ finiteRegionCharge Q Y.output = -finiteRegionCharge Q V := by
  obtain ⟨D, hD, solve⟩ := hQ.exists_preparedStartingReceiver_bounded_three
  refine ⟨D, hD, fun M hM hDM => ?_⟩
  obtain ⟨minimum, periodicFat, hMin, solve⟩ := solve M hM hDM
  refine ⟨minimum, periodicFat, hMin, fun a ha hPhase => ?_⟩
  obtain ⟨K, fat, clear, hFat, hClear, solve⟩ := solve a ha hPhase
  refine ⟨K, fat, clear, hFat, hClear, ?_⟩
  intro gap height hg hH J _ banned T pad minSpan turnMargin extra F f L s cut X G coarse enlargement
    aperture landingDepth outerDepth margin need slack anchor wing mesh travel hA hFT hPad hTurnPos hF hReserve hSize hSpan
    hTurn hLabel hBlocked hMargin hLandingDepth hMarginDepth hMeshMargin hRes hLocal hNear hHigh
  obtain ⟨lo, hi, z, w, u, hNest, hOut, hHiPhase, hLoPhase, hOuter, hPlane, hPL, hPU, hLo, hHi, hExactNear,
    _, _, _, _, _, _, _, hSame, hOffsets, hFree, hExact, hPositive⟩ :=
      solve gap height hg hH X G coarse enlargement aperture landingDepth outerDepth margin need slack hA hFT hPad
        hTurnPos hF hReserve hSize hSpan hTurn hLabel hBlocked hMargin hLandingDepth hMarginDepth hMeshMargin
        hRes hLocal hNear hHigh
  exact ⟨lo, hi, z, w, u, hNest, hOut, hHiPhase, hLoPhase, hOuter, hPlane, hPL, hPU, hLo, hHi, hExactNear,
    hSame, hOffsets, hFree, hExact, hPositive⟩

end ContinuousRectangleTilings
