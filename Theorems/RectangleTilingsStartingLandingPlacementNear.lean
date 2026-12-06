import Theorems.RectangleTilingsNativeRoomWallClearance
import Theorems.RectangleTilingsBoundedLandingEnclosure

/-! Jointly prepared wide landing for a literal starting column. -/
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 15000
noncomputable section

namespace ContinuousRectangleTilings

open RectilinearNetworkSkeleton

/-- The same rounded physical enclosure and landing plane used by the
ordinary receiver supply all pre-collar geometry of a starting receiver. -/
theorem FixedApertureBentExit.exists_startingLandingPlacement_bounded_with_padded_budget
    {J : Type} [Fintype J] {banned : Fin 3 → Finset ℤ}
    {T pad minSpan turnMargin extra : ℕ} {F : HalfOpenLatticeBox 3} {f L : Fin 3 → ℕ}
    {s : Fin 3 → Bool} {cut : ℤ}
    (X : FixedApertureBentExit J banned T pad minSpan turnMargin extra F f L s 1 cut)
    (G : HalfOpenLatticeBox 3) (coarse : Site 3) (enlargement fat landingDepth outerDepth margin : ℕ)
    (hFat : 0 < fat) (hFT : fat ≤ T) (hPad : fat ≤ pad) (hTurnPos : 0 < turnMargin)
    (hFL : ∀ j, fat ≤ f j ∧ f j + fat ≤ L j) (hSize : ∀ j, F.upper j - F.lower j = (f j : ℤ))
    (hSpan : fat ≤ X.native.span)
    (hTurn : (openCornerReach f L 0 : ℤ) + (fat : ℤ) ≤ cut ∧
      cut + X.turn + 3 * (T : ℤ) ≤ (openCornerReach f L 0 : ℤ) + extra)
    (hLabel : ∀ j ≠ (2 : Fin 3), X.far j = wideNativeFineLabel enlargement (coarse j) ∧ X.far j ∉ banned j)
    (hBlocked : ∀ j, blockedCohortMeshLabels (Finset.univ : Finset Unit) (fun _ => F) T j ⊆ banned j)
    (hMargin : 0 < margin) (hMarginDepth : margin ≤ landingDepth)
    (hMeshMargin : wideNativeGridScale T enlargement ≤ margin)
    (hRes : ∀ j ≠ (2 : Fin 3), (margin : ℤ) ≤ (openCornerReach f L j : ℤ) + fat) :
    let anchor := openCornerAnchor F s
    let wing := wideNativeGridWing T enlargement
    let mesh := wideNativeGridScale T enlargement
    let travel := extra + 4 * T + landingDepth
    (∀ j ≠ (2 : Fin 3), let r := (openCornerReach f L j : ℤ)
      let x := if j = (1 : Fin 3) then r + (X.native.span : ℤ) else cut + (X.turn : ℤ)
      r + (fat : ℤ) + wing ≤ x + (T : ℤ) ∧ x + 2 * (T : ℤ) + wing + fat ≤ r + extra) →
    (∀ j, openCornerAmbientLo anchor s G j = 0 ∨
      openCornerAmbientLo anchor s G j ≤ -(fat : ℤ) - (mesh : ℤ)) →
    (∀ j, (openCornerReach f L j : ℤ) + (travel : ℤ) + (fat : ℤ) + (mesh : ℤ) +
      (if j = 2 then (outerDepth : ℤ) else 0) ≤ openCornerAmbientHi anchor s G j) →
    ∃ lo hi : Site 3, ∃ z : ℤ,
      let R := openCornerBox anchor s lo hi
      let p := physicalChartCut anchor s 2 z
      let plain := nativeLandingChartBoxes .startingParked F R f L s (fun _ : Unit => (1 : Fin 3))
        (fun _ => X.native) (fun _ => X.far) wing p
      let oldLevels (j : Fin 3) := bentTrackChartLevels R plain j ∪ nativeRawPhysicalLevels anchor s f L j
      let old := (OpenCornerExteriorMode.startingParked.nativeObstacle anchor s f L : Set (Site 3)) ∪
        (X.native.bentTrackCells X.far 0 : Set (Site 3))
      let before := nativeBeforeLanding R (s 2) p
      let land := nativeLandingRoom R T wing X.far (s 2) p
      R.IsNestedIn G ∧ (nativeFarReceiver R (s 2) outerDepth).IsNestedIn G ∧
      (∀ j, (mesh : ℤ) ∣ physicalChartCut anchor s j (hi j)) ∧
      (∀ j, lo j = openCornerAmbientLo anchor s G j ∨ (mesh : ℤ) ∣ physicalChartCut anchor s j (lo j)) ∧
      (∀ j ≠ (2 : Fin 3), R.lower j ≤ (placedGridRoom mesh coarse).lower j ∧
        (placedGridRoom mesh coarse).upper j ≤ R.upper j) ∧
      (∀ j ≠ (2 : Fin 3), R.lower j + (margin : ℤ) ≤ land.lower j ∧
        land.upper j + (margin : ℤ) ≤ R.upper j) ∧
      (∀ j, (lo j = 0 ∧ openCornerAmbientLo anchor s G j = 0) ∨ lo j + (fat : ℤ) ≤ 0) ∧
      (∀ j, R.upper j - R.lower j ≤ (openCornerReach f L j : ℤ) + travel + 2 * (fat : ℤ) + 2 * mesh) ∧
      (∀ j, (openCornerReach f L j : ℤ) + (travel : ℤ) + (fat : ℤ) ≤ hi j) ∧
      (∀ j, lo j ≤ 0) ∧ (∀ j, (openCornerReach f L j : ℤ) + 1 ≤ hi j) ∧
      (L 2 : ℤ) + 1 ≤ z ∧ z + (landingDepth : ℤ) ≤ hi 2 ∧
      (T : ℤ) ∣ p ∧ R.lower 2 < p ∧ p < R.upper 2 ∧
      (∀ j, R.lower j + 1 ≤ (placedGridRoom T X.native.site).lower j ∧
        (placedGridRoom T X.native.site).upper j + 1 ≤ R.upper j) ∧
      (∀ j, R.lower j + 1 ≤ (placedGridRoom T X.far).lower j ∧
        (placedGridRoom T X.far).upper j + 1 ≤ R.upper j) ∧
      (∀ x ∈ old, if s 2 then p + 1 ≤ x 2 else x 2 + 1 < p) ∧
      (placedGridRoom T X.far).IsNestedIn before ∧
      (T : ℤ) ≤ (nativeDeliveryEnd before T X.far (s 2)).2 - (nativeDeliveryEnd before T X.far (s 2)).1 ∧
      Disjoint (nativeDeliveryCollar before T X.far (s 2)).cells old ∧
      (∀ j x y, x ∈ oldLevels j → y ∈ oldLevels j → x < y → (fat : ℤ) ≤ y - x) ∧
      (∀ x ∈ bentTrackChartLevels R plain 2, if s 2 then R.lower 2 < x →
          (landingDepth : ℤ) ≤ x - R.lower 2
        else x < R.upper 2 → (landingDepth : ℤ) ≤ R.upper 2 - x) ∧
      (∀ k, if s 0 then R.lower 0 < (plain k).lower 0 else (plain k).upper 0 < R.upper 0) ∧
      (∀ j ≠ (2 : Fin 3), R.lower j + (margin : ℤ) ≤ R.upper j) := by
  intro anchor wing mesh travel hLocal hNear hHigh
  let mode := OpenCornerExteriorMode.startingParked
  let axis : Unit → Fin 3 := fun _ => 1
  let Y : ∀ t : Unit, FixedApertureBentExit J banned T pad minSpan turnMargin extra F f L s (axis t) cut :=
    fun _ => X
  have hT := hFat.trans_le hFT
  have hMesh := hT.trans_le (wideNativeGridScale_ge T enlargement)
  have hSpanPos := hFat.trans_le hSpan
  have hL (j : Fin 3) : f j ≤ L j := (Nat.le_add_right _ _).trans (hFL j).2
  have hAxis (t : Unit) : axis t ≠ 2 := by decide
  have hCut : (openCornerReach f L 0 : ℤ) ≤ cut := by have h := hTurn.1; omega
  have hCut0 := (Int.natCast_nonneg _).trans hCut
  have hTurnFit (t : Unit) : let j := openCornerTurnAxis (axis t)
      cut + (Y t).turn + 3 * (T : ℤ) ≤ (openCornerReach f L j : ℤ) + extra := hTurn.2
  obtain ⟨lo, hi, z, hNest, hOut, hNearExact, hHi, hRWidth, hHiPhase, hLoPhase, hPlane, hWindow, hFar, hPL, hPU, hDepth⟩ :=
    exists_boundedAlignedNativeLandingEnclosure anchor s G f L T mesh fat extra landingDepth outerDepth
      hT hMesh hFat hFT hNear hHigh
  let R := openCornerBox anchor s lo hi
  let p := physicalChartCut anchor s 2 z
  let H := openCornerHull anchor s (openCornerPaddedReach f L extra)
  let before := nativeBeforeLanding R (s 2) p
  let land := nativeLandingRoom R T wing X.far (s 2) p
  have hLo (j : Fin 3) : lo j = 0 ∨ lo j + (fat : ℤ) ≤ 0 :=
    (hNearExact j).imp_left And.left
  have hlo (j : Fin 3) : lo j ≤ 0 := by rcases hLo j with h | h <;> omega
  have hFarBudget (j : Fin 3) : (openCornerReach f L j : ℤ) + extra + 4 * (T : ℤ) + landingDepth + fat ≤ hi j := by
    have h := hHi j
    push_cast at h
    omega
  have hHi' (j : Fin 3) : (openCornerReach f L j : ℤ) + (fat : ℤ) ≤ hi j := by
    have h := hFarBudget j
    omega
  have hSpanFit : (openCornerReach f L 1 : ℤ) + X.native.span + 3 * (T : ℤ) + fat ≤ hi 1 := by
    have h := (hLocal 1 (by decide)).2
    rw [if_pos rfl] at h
    have h' := hFarBudget 1
    have hw := Int.natCast_nonneg wing
    omega
  have hTurnHi : cut + X.turn + 3 * (T : ℤ) + fat ≤ hi 0 := by
    have h := hTurn.2
    have hi := hFarBudget 0
    omega
  have hReachF (j : Fin 3) : f j ≤ openCornerReach f L j := by
    fin_cases j
    · exact hL 0
    · simp [openCornerReach]
    · exact hL 2
  have hFHi (j : Fin 3) : (f j : ℤ) ≤ hi j := (Int.ofNat_le.mpr (hReachF j)).trans (by have h := hHi' j; omega)
  obtain ⟨hNearSite, hFarSite⟩ := X.strict_seedRoomMargins lo hi (hFat.trans_le hPad) hSpanPos hlo hFHi
    (by omega) hCut0 (hTurnPos.trans_le X.turn_min) (by
      change cut + X.turn + 3 * (T : ℤ) + 1 ≤ hi 0
      omega)
  have hSide (j : Fin 3) (hj : j ≠ 2) :
      R.lower j + (margin : ℤ) ≤ land.lower j ∧ land.upper j + (margin : ℤ) ≤ R.upper j := by
    have hm := Int.ofNat_le.mpr hMarginDepth
    have h := hFarBudget j
    exact X.wideLanding_tangentMargins lo hi wing fat margin p (by decide) hlo j hj
      (hRes j hj) (by omega) (hLocal j hj).1 (hLocal j hj).2
  have hLandWin (t : Unit) (j : Fin 3) (hj : j ≠ 2) :
      let orient (x : ℤ) := if s j then anchor j - x else x - anchor j
      nativeMeshWindow hi f L fat j (orient (land.lower j)) ∧ nativeMeshWindow hi f L fat j (orient (land.upper j)) :=
    X.landingWindow_of_outward_budget (by decide) R hi wing fat p j hj (hLocal j hj).1
      ((hLocal j hj).2.trans (by have h := hFarBudget j; omega))
  have hOuter := nativeWideGridOuterRoom_tangentFit R T enlargement X.far coarse (s 2) p
    (fun j hj => (hLabel j hj).1) (fun j hj => by
      have h := hSide j hj
      have hm : (wideNativeGridScale T enlargement : ℤ) ≤ margin := Int.ofNat_le.mpr hMeshMargin
      change _ ≤ land.lower j ∧ land.upper j + _ ≤ _
      exact ⟨by omega, by omega⟩)
  have hOld := nativeBentChartBoxes_nested_paddedHull banned mode F f L s axis (fun _ => cut) Y
    hT hTurnPos hAxis hL (fun _ => hSpanPos) (fun _ => hCut0) hTurnFit
  have hPadded (j : Fin 3) (hj : j ≠ 2) : (openCornerPaddedReach f L extra j : ℤ) ≤ hi j := by
    simp only [openCornerPaddedReach, if_neg hj, Nat.cast_add]
    have h := hFarBudget j
    omega
  obtain ⟨hRoom, hNormalDepth⟩ := nativeBeforeLanding_deliveries_of_paddedReach mode F f L s axis (fun _ => cut) Y
    lo hi z hT hTurnPos hAxis hL (fun _ => hSpanPos) (fun _ => hCut0) hTurnFit hlo hPadded hFar
  have hHull : H.IsNestedIn before := by
    intro j
    have hl := hlo j
    have hr := Int.natCast_nonneg (openCornerPaddedReach f L extra j)
    by_cases hj : j = 2
    · subst j
      cases hs : s 2 <;> simp [H, before, R, p, nativeBeforeLanding, openCornerHull,
        HalfOpenLatticeBox.axisSlab, openCornerBox, physicalChartCut, hs] <;> omega
    · have h := hPadded j hj
      cases hs : s j <;> simp [H, before, R, nativeBeforeLanding, openCornerHull,
        HalfOpenLatticeBox.axisSlab, Function.update_of_ne hj, openCornerBox, hs] <;> omega
  have hLast := nativeLandingLevels_farDepth mode F R f L s axis (fun t => (Y t).native) (fun t => (Y t).far)
    wing p landingDepth hPL.le hPU.le (by
      change (landingDepth : ℤ) + T ≤ if s 2 then p - R.lower 2 else R.upper 2 - p at hDepth
      omega) (fun t j => ⟨(hHull j).1.trans (hOld t j).1, (hOld t j).2.1, (hOld t j).2.2.trans (hHull j).2.2⟩) hRoom
  have hStrict := nativeLandingChart_strict_outward_x mode F R H f L s axis (fun t => (Y t).native)
    (fun t => (Y t).far) wing p (by
      have h := hFarBudget 0
      have hf := Int.natCast_pos.mpr hFat
      cases hs : s 0 <;> simp [H, R, openCornerHull, openCornerBox, openCornerPaddedReach, hs] <;> omega)
    hOld (fun _ => by
      change R.lower 0 < land.lower 0 ∧ land.upper 0 < R.upper 0
      have h := hSide 0 (by decide)
      have hm := Int.natCast_pos.mpr hMargin
      exact ⟨by omega, by omega⟩)
  have hBand := nativeLanding_old_band_of_paddedReach banned mode F f L s axis (fun _ => cut) Y
    hT hTurnPos hAxis hL (fun _ => hSpanPos) (fun _ => hCut0) hTurnFit z (by have hn := Int.natCast_nonneg T; omega)
  have hSafe := nativeDeliveryCollars_clear_of_private_labels before F mode f L s axis (fun _ => cut) Y
    hT hL hAxis (fun _ => hCut) hSize hBlocked (fun _ j hj => (hLabel j hj).2) (fun _ _ _ _ _ => Subsingleton.elim _ _)
  have hGrid := nativeLandingChartLevels_withRaw_gap banned T pad minSpan turnMargin extra mode F f L s axis (fun _ => cut) Y
    lo hi wing fat z hT hFT hPad hAxis hLo (fun j => (hFL j).1) (fun j => (hFL j).2) hHi'
    (fun _ => hSpan) (fun _ => hSpanFit) (fun _ => by
      change (openCornerReach f L 0 : ℤ) + fat ≤ cut + X.turn
      have h := hTurn.1
      have hn := Int.natCast_nonneg X.turn
      omega)
    (fun _ => hTurnHi) (wideNativeGridWing_period enlargement (dvd_refl T)) hPlane hWindow hLandWin
  have hHeight : (L 2 : ℤ) + 1 ≤ z := by
    have h : (openCornerPaddedReach f L extra 2 : ℤ) = L 2 := by simp [openCornerPaddedReach, openCornerReach]
    omega
  have hEnd : z + (landingDepth : ℤ) ≤ hi 2 := by
    cases hs : s 2 <;> simp [openCornerBox, physicalChartCut, hs] at hDepth <;> omega
  have hWidth (j : Fin 3) (_hj : j ≠ 2) : R.lower j + (margin : ℤ) ≤ R.upper j := by
    have h := hFarBudget j
    have hl := hlo j
    have hm := Int.ofNat_le.mpr hMarginDepth
    have hn := Int.natCast_nonneg (openCornerReach f L j)
    have he : R.upper j - R.lower j = hi j - lo j := openCornerBox_width anchor s lo hi j
    omega
  refine ⟨lo, hi, z, hNest, hOut, hHiPhase, hLoPhase, hOuter, hSide, hNearExact, hRWidth, fun j => (by have h := hFarBudget j; omega), hlo,
    fun j => by have h := hHi' j; omega, hHeight, hEnd, hPlane, hPL, hPU, hNearSite, hFarSite, ?_,
    hRoom (), hNormalDepth (), ?_, hGrid, hLast, hStrict, hWidth⟩
  · rintro x (hx | hx)
    · exact hBand x (Or.inl hx)
    · exact hBand x (Or.inr ⟨(), hx⟩)
  · exact (hSafe ()).mono_right (by rintro x (hx | hx); exact Or.inl hx; exact Or.inr ⟨(), hx⟩)


theorem FixedApertureBentExit.exists_startingLandingPlacement_bounded
    {J : Type} [Fintype J] {banned : Fin 3 → Finset ℤ}
    {T pad minSpan turnMargin extra : ℕ} {F : HalfOpenLatticeBox 3} {f L : Fin 3 → ℕ}
    {s : Fin 3 → Bool} {cut : ℤ}
    (X : FixedApertureBentExit J banned T pad minSpan turnMargin extra F f L s 1 cut)
    (G : HalfOpenLatticeBox 3) (coarse : Site 3) (enlargement fat landingDepth outerDepth margin : ℕ)
    (hFat : 0 < fat) (hFT : fat ≤ T) (hPad : fat ≤ pad) (hTurnPos : 0 < turnMargin)
    (hFL : ∀ j, fat ≤ f j ∧ f j + fat ≤ L j) (hSize : ∀ j, F.upper j - F.lower j = (f j : ℤ))
    (hSpan : fat ≤ X.native.span)
    (hTurn : (openCornerReach f L 0 : ℤ) + (fat : ℤ) ≤ cut ∧
      cut + X.turn + 3 * (T : ℤ) ≤ (openCornerReach f L 0 : ℤ) + extra)
    (hLabel : ∀ j ≠ (2 : Fin 3), X.far j = wideNativeFineLabel enlargement (coarse j) ∧ X.far j ∉ banned j)
    (hBlocked : ∀ j, blockedCohortMeshLabels (Finset.univ : Finset Unit) (fun _ => F) T j ⊆ banned j)
    (hMargin : 0 < margin) (hMarginDepth : margin ≤ landingDepth)
    (hMeshMargin : wideNativeGridScale T enlargement ≤ margin)
    (hRes : ∀ j ≠ (2 : Fin 3), (margin : ℤ) ≤ (openCornerReach f L j : ℤ) + fat) :
    let anchor := openCornerAnchor F s
    let wing := wideNativeGridWing T enlargement
    let mesh := wideNativeGridScale T enlargement
    let travel := extra + 4 * T + landingDepth
    (∀ j ≠ (2 : Fin 3), let r := (openCornerReach f L j : ℤ)
      let x := if j = (1 : Fin 3) then r + (X.native.span : ℤ) else cut + (X.turn : ℤ)
      r + (fat : ℤ) + wing ≤ x + (T : ℤ) ∧ x + 2 * (T : ℤ) + wing + fat ≤ r + extra) →
    (∀ j, openCornerAmbientLo anchor s G j = 0 ∨
      openCornerAmbientLo anchor s G j ≤ -(fat : ℤ) - (mesh : ℤ)) →
    (∀ j, (openCornerReach f L j : ℤ) + (travel : ℤ) + (fat : ℤ) + (mesh : ℤ) +
      (if j = 2 then (outerDepth : ℤ) else 0) ≤ openCornerAmbientHi anchor s G j) →
    ∃ lo hi : Site 3, ∃ z : ℤ,
      let R := openCornerBox anchor s lo hi
      let p := physicalChartCut anchor s 2 z
      let plain := nativeLandingChartBoxes .startingParked F R f L s (fun _ : Unit => (1 : Fin 3))
        (fun _ => X.native) (fun _ => X.far) wing p
      let oldLevels (j : Fin 3) := bentTrackChartLevels R plain j ∪ nativeRawPhysicalLevels anchor s f L j
      let old := (OpenCornerExteriorMode.startingParked.nativeObstacle anchor s f L : Set (Site 3)) ∪
        (X.native.bentTrackCells X.far 0 : Set (Site 3))
      let before := nativeBeforeLanding R (s 2) p
      let land := nativeLandingRoom R T wing X.far (s 2) p
      R.IsNestedIn G ∧ (nativeFarReceiver R (s 2) outerDepth).IsNestedIn G ∧
      (∀ j, (mesh : ℤ) ∣ physicalChartCut anchor s j (hi j)) ∧
      (∀ j, lo j = openCornerAmbientLo anchor s G j ∨ (mesh : ℤ) ∣ physicalChartCut anchor s j (lo j)) ∧
      (∀ j ≠ (2 : Fin 3), R.lower j ≤ (placedGridRoom mesh coarse).lower j ∧
        (placedGridRoom mesh coarse).upper j ≤ R.upper j) ∧
      (∀ j ≠ (2 : Fin 3), R.lower j + (margin : ℤ) ≤ land.lower j ∧
        land.upper j + (margin : ℤ) ≤ R.upper j) ∧
      (∀ j, (lo j = 0 ∧ openCornerAmbientLo anchor s G j = 0) ∨ lo j + (fat : ℤ) ≤ 0) ∧
      (∀ j, R.upper j - R.lower j ≤ (openCornerReach f L j : ℤ) + travel + 2 * (fat : ℤ) + 2 * mesh) ∧
      (∀ j, lo j ≤ 0) ∧ (∀ j, (openCornerReach f L j : ℤ) + 1 ≤ hi j) ∧
      (L 2 : ℤ) + 1 ≤ z ∧ z + (landingDepth : ℤ) ≤ hi 2 ∧
      (T : ℤ) ∣ p ∧ R.lower 2 < p ∧ p < R.upper 2 ∧
      (∀ j, R.lower j + 1 ≤ (placedGridRoom T X.native.site).lower j ∧
        (placedGridRoom T X.native.site).upper j + 1 ≤ R.upper j) ∧
      (∀ j, R.lower j + 1 ≤ (placedGridRoom T X.far).lower j ∧
        (placedGridRoom T X.far).upper j + 1 ≤ R.upper j) ∧
      (∀ x ∈ old, if s 2 then p + 1 ≤ x 2 else x 2 + 1 < p) ∧
      (placedGridRoom T X.far).IsNestedIn before ∧
      (T : ℤ) ≤ (nativeDeliveryEnd before T X.far (s 2)).2 - (nativeDeliveryEnd before T X.far (s 2)).1 ∧
      Disjoint (nativeDeliveryCollar before T X.far (s 2)).cells old ∧
      (∀ j x y, x ∈ oldLevels j → y ∈ oldLevels j → x < y → (fat : ℤ) ≤ y - x) ∧
      (∀ x ∈ bentTrackChartLevels R plain 2, if s 2 then R.lower 2 < x →
          (landingDepth : ℤ) ≤ x - R.lower 2
        else x < R.upper 2 → (landingDepth : ℤ) ≤ R.upper 2 - x) ∧
      (∀ k, if s 0 then R.lower 0 < (plain k).lower 0 else (plain k).upper 0 < R.upper 0) ∧
      (∀ j ≠ (2 : Fin 3), R.lower j + (margin : ℤ) ≤ R.upper j) := by
  intro anchor wing mesh travel hLocal hNear hHigh
  obtain ⟨lo, hi, z, hNest, hOut, hHiPhase, hLoPhase, hOuter, hSide, hNearExact, hRWidth, _,
    hlo, hHi, hHeight, hEnd, hPlane, hPL, hPU, hNearSite, hFarSite, hBand, hRoom,
    hNormalDepth, hSafe, hGrid, hLast, hStrict, hWidth⟩ :=
      X.exists_startingLandingPlacement_bounded_with_padded_budget G coarse enlargement fat landingDepth outerDepth margin
        hFat hFT hPad hTurnPos hFL hSize hSpan hTurn hLabel hBlocked hMargin hMarginDepth
        hMeshMargin hRes hLocal hNear hHigh
  exact ⟨lo, hi, z, hNest, hOut, hHiPhase, hLoPhase, hOuter, hSide, hNearExact, hRWidth,
    hlo, hHi, hHeight, hEnd, hPlane, hPL, hPU, hNearSite, hFarSite, hBand, hRoom,
    hNormalDepth, hSafe, hGrid, hLast, hStrict, hWidth⟩

/-- Keep the original interface for callers that do not need the enclosure bounds. -/
theorem FixedApertureBentExit.exists_startingLandingPlacement_withNearReadback
    {J : Type} [Fintype J] {banned : Fin 3 → Finset ℤ}
    {T pad minSpan turnMargin extra : ℕ} {F : HalfOpenLatticeBox 3} {f L : Fin 3 → ℕ}
    {s : Fin 3 → Bool} {cut : ℤ}
    (X : FixedApertureBentExit J banned T pad minSpan turnMargin extra F f L s 1 cut)
    (G : HalfOpenLatticeBox 3) (coarse : Site 3) (enlargement fat landingDepth outerDepth margin : ℕ)
    (hFat : 0 < fat) (hFT : fat ≤ T) (hPad : fat ≤ pad) (hTurnPos : 0 < turnMargin)
    (hFL : ∀ j, fat ≤ f j ∧ f j + fat ≤ L j) (hSize : ∀ j, F.upper j - F.lower j = (f j : ℤ))
    (hSpan : fat ≤ X.native.span)
    (hTurn : (openCornerReach f L 0 : ℤ) + (fat : ℤ) ≤ cut ∧
      cut + X.turn + 3 * (T : ℤ) ≤ (openCornerReach f L 0 : ℤ) + extra)
    (hLabel : ∀ j ≠ (2 : Fin 3), X.far j = wideNativeFineLabel enlargement (coarse j) ∧ X.far j ∉ banned j)
    (hBlocked : ∀ j, blockedCohortMeshLabels (Finset.univ : Finset Unit) (fun _ => F) T j ⊆ banned j)
    (hMargin : 0 < margin) (hMarginDepth : margin ≤ landingDepth)
    (hMeshMargin : wideNativeGridScale T enlargement ≤ margin)
    (hRes : ∀ j ≠ (2 : Fin 3), (margin : ℤ) ≤ (openCornerReach f L j : ℤ) + fat) :
    let anchor := openCornerAnchor F s
    let wing := wideNativeGridWing T enlargement
    let mesh := wideNativeGridScale T enlargement
    let travel := extra + 4 * T + landingDepth
    (∀ j ≠ (2 : Fin 3), let r := (openCornerReach f L j : ℤ)
      let x := if j = (1 : Fin 3) then r + (X.native.span : ℤ) else cut + (X.turn : ℤ)
      r + (fat : ℤ) + wing ≤ x + (T : ℤ) ∧ x + 2 * (T : ℤ) + wing + fat ≤ r + extra) →
    (∀ j, openCornerAmbientLo anchor s G j = 0 ∨
      openCornerAmbientLo anchor s G j ≤ -(fat : ℤ) - (mesh : ℤ)) →
    (∀ j, (openCornerReach f L j : ℤ) + (travel : ℤ) + (fat : ℤ) + (mesh : ℤ) +
      (if j = 2 then (outerDepth : ℤ) else 0) ≤ openCornerAmbientHi anchor s G j) →
    ∃ lo hi : Site 3, ∃ z : ℤ,
      let R := openCornerBox anchor s lo hi
      let p := physicalChartCut anchor s 2 z
      let plain := nativeLandingChartBoxes .startingParked F R f L s (fun _ : Unit => (1 : Fin 3))
        (fun _ => X.native) (fun _ => X.far) wing p
      let oldLevels (j : Fin 3) := bentTrackChartLevels R plain j ∪ nativeRawPhysicalLevels anchor s f L j
      let old := (OpenCornerExteriorMode.startingParked.nativeObstacle anchor s f L : Set (Site 3)) ∪
        (X.native.bentTrackCells X.far 0 : Set (Site 3))
      let before := nativeBeforeLanding R (s 2) p
      let land := nativeLandingRoom R T wing X.far (s 2) p
      R.IsNestedIn G ∧ (nativeFarReceiver R (s 2) outerDepth).IsNestedIn G ∧
      (∀ j, (mesh : ℤ) ∣ physicalChartCut anchor s j (hi j)) ∧
      (∀ j, lo j = openCornerAmbientLo anchor s G j ∨ (mesh : ℤ) ∣ physicalChartCut anchor s j (lo j)) ∧
      (∀ j ≠ (2 : Fin 3), R.lower j ≤ (placedGridRoom mesh coarse).lower j ∧
        (placedGridRoom mesh coarse).upper j ≤ R.upper j) ∧
      (∀ j ≠ (2 : Fin 3), R.lower j + (margin : ℤ) ≤ land.lower j ∧
        land.upper j + (margin : ℤ) ≤ R.upper j) ∧
      (∀ j, (lo j = 0 ∧ openCornerAmbientLo anchor s G j = 0) ∨ lo j + (fat : ℤ) ≤ 0) ∧
      (∀ j, lo j ≤ 0) ∧ (∀ j, (openCornerReach f L j : ℤ) + 1 ≤ hi j) ∧
      (L 2 : ℤ) + 1 ≤ z ∧ z + (landingDepth : ℤ) ≤ hi 2 ∧
      (T : ℤ) ∣ p ∧ R.lower 2 < p ∧ p < R.upper 2 ∧
      (∀ j, R.lower j + 1 ≤ (placedGridRoom T X.native.site).lower j ∧
        (placedGridRoom T X.native.site).upper j + 1 ≤ R.upper j) ∧
      (∀ j, R.lower j + 1 ≤ (placedGridRoom T X.far).lower j ∧
        (placedGridRoom T X.far).upper j + 1 ≤ R.upper j) ∧
      (∀ x ∈ old, if s 2 then p + 1 ≤ x 2 else x 2 + 1 < p) ∧
      (placedGridRoom T X.far).IsNestedIn before ∧
      (T : ℤ) ≤ (nativeDeliveryEnd before T X.far (s 2)).2 - (nativeDeliveryEnd before T X.far (s 2)).1 ∧
      Disjoint (nativeDeliveryCollar before T X.far (s 2)).cells old ∧
      (∀ j x y, x ∈ oldLevels j → y ∈ oldLevels j → x < y → (fat : ℤ) ≤ y - x) ∧
      (∀ x ∈ bentTrackChartLevels R plain 2, if s 2 then R.lower 2 < x →
          (landingDepth : ℤ) ≤ x - R.lower 2
        else x < R.upper 2 → (landingDepth : ℤ) ≤ R.upper 2 - x) ∧
      (∀ k, if s 0 then R.lower 0 < (plain k).lower 0 else (plain k).upper 0 < R.upper 0) ∧
      (∀ j ≠ (2 : Fin 3), R.lower j + (margin : ℤ) ≤ R.upper j) := by
  intro anchor wing mesh travel hLocal hNear hHigh
  obtain ⟨lo, hi, z, hNest, hOut, hHiPhase, hLoPhase, hOuter, hSide, hNearExact, _,
    hlo, hHi, hHeight, hEnd, hPlane, hPL, hPU, hNearSite, hFarSite, hBand, hRoom,
    hNormalDepth, hSafe, hGrid, hLast, hStrict, hWidth⟩ :=
      X.exists_startingLandingPlacement_bounded G coarse enlargement fat landingDepth outerDepth margin
        hFat hFT hPad hTurnPos hFL hSize hSpan hTurn hLabel hBlocked hMargin hMarginDepth
        hMeshMargin hRes hLocal hNear hHigh
  exact ⟨lo, hi, z, hNest, hOut, hHiPhase, hLoPhase, hOuter, hSide, hNearExact,
    hlo, hHi, hHeight, hEnd, hPlane, hPL, hPU, hNearSite, hFarSite, hBand, hRoom,
    hNormalDepth, hSafe, hGrid, hLast, hStrict, hWidth⟩

end ContinuousRectangleTilings
