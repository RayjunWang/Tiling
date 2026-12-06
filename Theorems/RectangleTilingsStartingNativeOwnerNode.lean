import Theorems.RectangleTilingsOrdinaryNativeOwnerNode
import Theorems.RectangleTilingsPreparedStartingReceiverNear

/-! Select the literal direct collar and Q outlet on an actual starting-parked owner. -/
set_option autoImplicit false
set_option maxHeartbeats 6100000
set_option maxRecDepth 16000
noncomputable section

namespace ContinuousRectangleTilings

open LiteralCohortTags RectilinearNetworkSkeleton

def FixedApertureBentExit.reindexAxis
    {J : Type} [Fintype J] {banned : Fin 3 → Finset ℤ}
    {T pad minSpan turnMargin extra : ℕ} {F : HalfOpenLatticeBox 3}
    {f L : Fin 3 → ℕ} {s : Fin 3 → Bool} {axis axis' : Fin 3} {cut : ℤ}
    (X : FixedApertureBentExit J banned T pad minSpan turnMargin extra F f L s axis cut)
    (h : axis = axis') :
    FixedApertureBentExit J banned T pad minSpan turnMargin extra F f L s axis' cut := h ▸ X

theorem FixedApertureBentExit.reindexAxis_readback
    {J : Type} [Fintype J] {banned : Fin 3 → Finset ℤ}
    {T pad minSpan turnMargin extra : ℕ} {F : HalfOpenLatticeBox 3}
    {f L : Fin 3 → ℕ} {s : Fin 3 → Bool} {axis axis' : Fin 3} {cut : ℤ}
    (X : FixedApertureBentExit J banned T pad minSpan turnMargin extra F f L s axis cut)
    (h : axis = axis') :
    (X.reindexAxis h).far = X.far ∧ (X.reindexAxis h).native.span = X.native.span ∧
      (X.reindexAxis h).turn = X.turn := by cases h; exact ⟨rfl, rfl, rfl⟩

/-- The exact G continuation of a starting-parked native node is
read directly from its selected global track. Its genuine local
Q receiver omits the protected direct collar and the trimmed G path. -/
theorem TwoAxisCondition.exists_startingNativeOwnerNode_with_padded_budget_three
    {Q : Finset (Box 3)} (hQ : TwoAxisCondition Q) :
    ∃ D : ℕ, 0 < D ∧ ∀ (M : ℕ+) (_hM : ∀ B ∈ Q, ∀ j, (B j : ℕ) ∣ (M : ℕ)),
      D ≤ (M : ℕ) → ∃ minimum periodicFat : ℕ, 0 < minimum ∧
      ∀ a : ℕ, minimum ≤ a → Nat.ModEq (M : ℕ) a 1 →
      ∃ K fat clearance : ℕ, 0 < fat ∧ 0 < clearance ∧
      ∀ gap height : ℕ, clearance ≤ gap → a * M + gap ≤ height →
      ∀ {ι J : Type} [Fintype J]
        (S : Finset ι) (level : ι → ℤ) (len : ι → ℕ) (start top : ℤ)
        (F G : ↥S → HalfOpenLatticeBox 3) (f L : ↥S → Fin 3 → ℕ) (s : ↥S → Fin 3 → Bool)
        (banned : Fin 3 → Finset ℤ) (T pad minSpan turnMargin extra : ℕ)
        (cut : Slot S level len start top → ℤ),
      let I := Slot S level len start top
      let own := eventOwner S level len start top
      let dir := LiteralCohortTags.axis S level len start top
      ∀ (X : ∀ t : I, FixedApertureBentExit J banned T pad minSpan turnMargin extra
          (F (own t)) (f (own t)) (L (own t)) (s (own t)) (dir t) (cut t))
        (coarse : I → Site 3) (enlargement aperture landingDepth outerDepth margin : ℕ)
        (need : Fin 3 → ℕ) (slack : ℕ) (i : ↥(startingCollarSlots S level len start top)),
      let t := i.val
      let v := own t
      let Y := (X t).reindexAxis (startingSlot_axis S level len start top i)
      let anchor := openCornerAnchor (F v) (s v)
      let wing := wideNativeGridWing T enlargement
      let mesh := wideNativeGridScale T enlargement
      let travel := extra + 4 * T + landingDepth
      let required := ((((22 * 22) ^ 3 + 27) * projectedOutletWindowWidth M a K gap : ℕ) : ℤ)
      fat ≤ aperture → aperture ≤ T → aperture ≤ pad → 0 < turnMargin →
      (∀ j, aperture ≤ f v j ∧ periodicFat ≤ f v j ∧ periodicFat ≤ need j) →
      (∀ j, f v j + need j + endpointAvoidanceWidth 24 M fat + (aperture + slack) ≤ L v j) →
      (∀ j, (F v).upper j - (F v).lower j = (f v j : ℤ)) →
      aperture ≤ (X t).native.span →
      ((openCornerReach (f v) (L v) 0 : ℤ) + (aperture : ℤ) ≤ cut t ∧
        cut t + (X t).turn + 3 * (T : ℤ) ≤ (openCornerReach (f v) (L v) 0 : ℤ) + extra) →
      (∀ j ≠ (2 : Fin 3), let r := (openCornerReach (f v) (L v) j : ℤ)
        let z := if j = (1 : Fin 3) then r + ((X t).native.span : ℤ) else cut t + ((X t).turn : ℤ)
        r + (aperture : ℤ) + wing ≤ z + (T : ℤ) ∧ z + 2 * (T : ℤ) + wing + aperture ≤ r + extra) →
      (∀ j ≠ (2 : Fin 3), (X t).far j = wideNativeFineLabel enlargement (coarse t j) ∧ (X t).far j ∉ banned j) →
      (∀ j, blockedCohortMeshLabels (Finset.univ : Finset ↥S) F T j ⊆ banned j) →
      required < (margin : ℤ) → a * M + gap ≤ landingDepth → margin ≤ landingDepth → mesh ≤ margin →
      (∀ j ≠ (2 : Fin 3), (margin : ℤ) ≤ (openCornerReach (f v) (L v) j : ℤ) + aperture) →
      (∀ j, openCornerAmbientLo anchor (s v) (G v) j = 0 ∨
        openCornerAmbientLo anchor (s v) (G v) j ≤ -(aperture : ℤ) - (mesh : ℤ)) →
      (∀ j, (openCornerReach (f v) (L v) j : ℤ) + travel + (aperture : ℤ) + mesh +
        (if j = 2 then (outerDepth : ℤ) else 0) ≤ openCornerAmbientHi anchor (s v) (G v) j) →
      ∃ lo hi : Site 3, ∃ z : ℤ, ∃ w u : Fin 2 → ℕ,
        let R := openCornerBox anchor (s v) lo hi
        let plane := physicalChartCut anchor (s v) 2 z
        let C : StartingColumnCollar := ⟨anchor, s v, f v, L v, w, u⟩
        let before := nativeBeforeLanding R (s v 2) plane
        let land := nativeLandingRoom R T wing Y.far (s v 2) plane
        let old := (OpenCornerExteriorMode.startingParked.nativeObstacle anchor (s v) (f v) (L v) : Set (Site 3)) ∪
          (Y.native.bentTrackCells Y.far 0 : Set (Site 3))
        let occupied := (C.original.footprint.finsetCells ∪ C.directBase ∪ C.remainingG) ∪ Y.nativePathCore R wing plane
        let widths (j : Fin 3) := (![u 0, w 0, w 1] : Fin 3 → ℕ) j
        R.IsNestedIn (G v) ∧ (nativeFarReceiver R (s v 2) outerDepth).IsNestedIn (G v) ∧
        (∀ j, (mesh : ℤ) ∣ physicalChartCut anchor (s v) j (hi j)) ∧
        (∀ j, lo j = openCornerAmbientLo anchor (s v) (G v) j ∨ (mesh : ℤ) ∣ physicalChartCut anchor (s v) j (lo j)) ∧
        (∀ j, lo j ≤ 0) ∧ (∀ j, (openCornerReach (f v) (L v) j : ℤ) + 1 ≤ hi j) ∧
        (∀ j, (lo j = 0 ∧ openCornerAmbientLo anchor (s v) (G v) j = 0) ∨ lo j + (aperture : ℤ) ≤ 0) ∧
        (∀ j, R.upper j - R.lower j ≤ (openCornerReach (f v) (L v) j : ℤ) + travel + 2 * (aperture : ℤ) + 2 * mesh) ∧
        (∀ j, (openCornerReach (f v) (L v) j : ℤ) + (travel : ℤ) + (aperture : ℤ) ≤ hi j) ∧
        (T : ℤ) ∣ plane ∧ R.lower 2 < plane ∧ plane < R.upper 2 ∧
        (if s v 2 then (landingDepth : ℤ) ≤ plane - R.lower 2 else (landingDepth : ℤ) ≤ R.upper 2 - plane) ∧
        (∀ x ∈ old, if s v 2 then plane + 1 ≤ x 2 else x 2 + 1 < plane) ∧
        (placedGridRoom T Y.far).IsNestedIn before ∧
        (T : ℤ) ≤ (nativeDeliveryEnd before T Y.far (s v 2)).2 - (nativeDeliveryEnd before T Y.far (s v 2)).1 ∧
        Disjoint (nativeDeliveryCollar before T Y.far (s v 2)).cells old ∧
        (∀ j ≠ (2 : Fin 3), R.lower j ≤ (placedGridRoom mesh (coarse t)).lower j ∧
          (placedGridRoom mesh (coarse t)).upper j ≤ R.upper j) ∧
        (∀ j ≠ (2 : Fin 3), R.lower j + (margin : ℤ) ≤ land.lower j ∧ land.upper j + (margin : ℤ) ≤ R.upper j) ∧
        u 0 = u 1 ∧ (∀ j, need j ≤ widths j ∧ (M : ℕ) ∣ widths j ∧ f v j + widths j + (fat + slack) ≤ L v j) ∧
        ∃ N : ProjectedReceiverSite Q M a K gap height R occupied,
          N.axis = 2 ∧ N.side = s v 2 ∧ N.required = required := by
  obtain ⟨D, hD, solve⟩ := hQ.exists_preparedStartingReceiver_bounded_with_padded_budget_three
  refine ⟨D, hD, fun M hM hDM => ?_⟩
  obtain ⟨minimum, periodicFat, hMin, solve⟩ := solve M hM hDM
  refine ⟨minimum, periodicFat, hMin, fun a ha hPhase => ?_⟩
  obtain ⟨K, fat, clear, hFat, hClr, solve⟩ := solve a ha hPhase
  refine ⟨K, fat, clear, hFat, hClr, ?_⟩
  intro gap height hGap hHeight ι J _ S level len start top F G f L s banned T pad minSpan turnMargin extra cut
    I own dir X coarse enlargement aperture landingDepth outerDepth margin need slack i t v Y anchor wing mesh travel required
    hFA hAT hAP hTurnP hFL hReserve hSize hSpan hTurn hLocal hLabel hBanned hOverlap hHeightL hLM hMM hRes hNear hHigh
  obtain ⟨hYFar, hYSpan, hYTurn⟩ := (X t).reindexAxis_readback (startingSlot_axis S level len start top i)
  change Y.far = (X t).far at hYFar
  change Y.native.span = (X t).native.span at hYSpan
  change Y.turn = (X t).turn at hYTurn
  have hMargin : 0 < margin := by
    have h : 0 ≤ required := Int.natCast_nonneg _
    omega
  have hBlocked (j : Fin 3) : blockedCohortMeshLabels (Finset.univ : Finset Unit) (fun _ => F v) T j ⊆ banned j :=
    (oneOwner_blockedCohortMeshLabels_subset S F T v j).trans (hBanned j)
  obtain ⟨lo, hi, z, w, u, hNest, hOut, hHiPhase, hLoPhase, hRoom, hPlane, hPL, hPU, hLo, hHi, hExactNear,
    hWidth, hPaddedBudget, hLand, hOld, hPlaced, hColDep, hSafe, hDep, hSame, hOffsets, hFree, hExact, hFill⟩ :=
    solve gap height hGap hHeight Y (G v) (coarse t) enlargement aperture landingDepth outerDepth margin need slack
      hFA hAT hAP hTurnP hFL hReserve hSize (by simpa only [hYSpan] using hSpan) (by simpa only [hYTurn] using hTurn)
      (fun j hj => by simpa only [hYFar] using hLabel j hj) hBlocked hMargin hHeightL hLM hMM hRes
      (fun j hj => by simpa only [hYSpan, hYTurn] using hLocal j hj) hNear hHigh
  refine ⟨lo, hi, z, w, u, hNest, hOut, hHiPhase, hLoPhase, hLo, hHi, hExactNear, hWidth, hPaddedBudget, hPlane, hPL, hPU,
    hDep, hOld, hPlaced, hColDep, hSafe, hRoom, hLand, hSame, hOffsets, ?_⟩
  let R := openCornerBox anchor (s v) lo hi
  let free := nativeFreeCornerWindow R (s v 2) margin
  refine ⟨⟨2, s v 2, free, required, ?_, ?_⟩, rfl, rfl, rfl⟩
  · intro j hj
    have h := hFree j hj
    change free.lower j = R.lower j ∧ free.upper j = R.lower j + (margin : ℤ) at h
    exact ⟨h.1, by rw [h.1, h.2]; omega⟩
  · intro receiver hr
    obtain ⟨Z, hA, hS, hH, hT, hPositive, _⟩ := hFill receiver hr
    exact ⟨Z, hA, hS, hH, hT, by rw [← hExact]; exact hPositive⟩


theorem TwoAxisCondition.exists_startingNativeOwnerNode_three
    {Q : Finset (Box 3)} (hQ : TwoAxisCondition Q) :
    ∃ D : ℕ, 0 < D ∧ ∀ (M : ℕ+) (_hM : ∀ B ∈ Q, ∀ j, (B j : ℕ) ∣ (M : ℕ)),
      D ≤ (M : ℕ) → ∃ minimum periodicFat : ℕ, 0 < minimum ∧
      ∀ a : ℕ, minimum ≤ a → Nat.ModEq (M : ℕ) a 1 →
      ∃ K fat clearance : ℕ, 0 < fat ∧ 0 < clearance ∧
      ∀ gap height : ℕ, clearance ≤ gap → a * M + gap ≤ height →
      ∀ {ι J : Type} [Fintype J]
        (S : Finset ι) (level : ι → ℤ) (len : ι → ℕ) (start top : ℤ)
        (F G : ↥S → HalfOpenLatticeBox 3) (f L : ↥S → Fin 3 → ℕ) (s : ↥S → Fin 3 → Bool)
        (banned : Fin 3 → Finset ℤ) (T pad minSpan turnMargin extra : ℕ)
        (cut : Slot S level len start top → ℤ),
      let I := Slot S level len start top
      let own := eventOwner S level len start top
      let dir := LiteralCohortTags.axis S level len start top
      ∀ (X : ∀ t : I, FixedApertureBentExit J banned T pad minSpan turnMargin extra
          (F (own t)) (f (own t)) (L (own t)) (s (own t)) (dir t) (cut t))
        (coarse : I → Site 3) (enlargement aperture landingDepth outerDepth margin : ℕ)
        (need : Fin 3 → ℕ) (slack : ℕ) (i : ↥(startingCollarSlots S level len start top)),
      let t := i.val
      let v := own t
      let Y := (X t).reindexAxis (startingSlot_axis S level len start top i)
      let anchor := openCornerAnchor (F v) (s v)
      let wing := wideNativeGridWing T enlargement
      let mesh := wideNativeGridScale T enlargement
      let travel := extra + 4 * T + landingDepth
      let required := ((((22 * 22) ^ 3 + 27) * projectedOutletWindowWidth M a K gap : ℕ) : ℤ)
      fat ≤ aperture → aperture ≤ T → aperture ≤ pad → 0 < turnMargin →
      (∀ j, aperture ≤ f v j ∧ periodicFat ≤ f v j ∧ periodicFat ≤ need j) →
      (∀ j, f v j + need j + endpointAvoidanceWidth 24 M fat + (aperture + slack) ≤ L v j) →
      (∀ j, (F v).upper j - (F v).lower j = (f v j : ℤ)) →
      aperture ≤ (X t).native.span →
      ((openCornerReach (f v) (L v) 0 : ℤ) + (aperture : ℤ) ≤ cut t ∧
        cut t + (X t).turn + 3 * (T : ℤ) ≤ (openCornerReach (f v) (L v) 0 : ℤ) + extra) →
      (∀ j ≠ (2 : Fin 3), let r := (openCornerReach (f v) (L v) j : ℤ)
        let z := if j = (1 : Fin 3) then r + ((X t).native.span : ℤ) else cut t + ((X t).turn : ℤ)
        r + (aperture : ℤ) + wing ≤ z + (T : ℤ) ∧ z + 2 * (T : ℤ) + wing + aperture ≤ r + extra) →
      (∀ j ≠ (2 : Fin 3), (X t).far j = wideNativeFineLabel enlargement (coarse t j) ∧ (X t).far j ∉ banned j) →
      (∀ j, blockedCohortMeshLabels (Finset.univ : Finset ↥S) F T j ⊆ banned j) →
      required < (margin : ℤ) → a * M + gap ≤ landingDepth → margin ≤ landingDepth → mesh ≤ margin →
      (∀ j ≠ (2 : Fin 3), (margin : ℤ) ≤ (openCornerReach (f v) (L v) j : ℤ) + aperture) →
      (∀ j, openCornerAmbientLo anchor (s v) (G v) j = 0 ∨
        openCornerAmbientLo anchor (s v) (G v) j ≤ -(aperture : ℤ) - (mesh : ℤ)) →
      (∀ j, (openCornerReach (f v) (L v) j : ℤ) + travel + (aperture : ℤ) + mesh +
        (if j = 2 then (outerDepth : ℤ) else 0) ≤ openCornerAmbientHi anchor (s v) (G v) j) →
      ∃ lo hi : Site 3, ∃ z : ℤ, ∃ w u : Fin 2 → ℕ,
        let R := openCornerBox anchor (s v) lo hi
        let plane := physicalChartCut anchor (s v) 2 z
        let C : StartingColumnCollar := ⟨anchor, s v, f v, L v, w, u⟩
        let before := nativeBeforeLanding R (s v 2) plane
        let land := nativeLandingRoom R T wing Y.far (s v 2) plane
        let old := (OpenCornerExteriorMode.startingParked.nativeObstacle anchor (s v) (f v) (L v) : Set (Site 3)) ∪
          (Y.native.bentTrackCells Y.far 0 : Set (Site 3))
        let occupied := (C.original.footprint.finsetCells ∪ C.directBase ∪ C.remainingG) ∪ Y.nativePathCore R wing plane
        let widths (j : Fin 3) := (![u 0, w 0, w 1] : Fin 3 → ℕ) j
        R.IsNestedIn (G v) ∧ (nativeFarReceiver R (s v 2) outerDepth).IsNestedIn (G v) ∧
        (∀ j, (mesh : ℤ) ∣ physicalChartCut anchor (s v) j (hi j)) ∧
        (∀ j, lo j = openCornerAmbientLo anchor (s v) (G v) j ∨ (mesh : ℤ) ∣ physicalChartCut anchor (s v) j (lo j)) ∧
        (∀ j, lo j ≤ 0) ∧ (∀ j, (openCornerReach (f v) (L v) j : ℤ) + 1 ≤ hi j) ∧
        (∀ j, (lo j = 0 ∧ openCornerAmbientLo anchor (s v) (G v) j = 0) ∨ lo j + (aperture : ℤ) ≤ 0) ∧
        (∀ j, R.upper j - R.lower j ≤ (openCornerReach (f v) (L v) j : ℤ) + travel + 2 * (aperture : ℤ) + 2 * mesh) ∧
        (T : ℤ) ∣ plane ∧ R.lower 2 < plane ∧ plane < R.upper 2 ∧
        (if s v 2 then (landingDepth : ℤ) ≤ plane - R.lower 2 else (landingDepth : ℤ) ≤ R.upper 2 - plane) ∧
        (∀ x ∈ old, if s v 2 then plane + 1 ≤ x 2 else x 2 + 1 < plane) ∧
        (placedGridRoom T Y.far).IsNestedIn before ∧
        (T : ℤ) ≤ (nativeDeliveryEnd before T Y.far (s v 2)).2 - (nativeDeliveryEnd before T Y.far (s v 2)).1 ∧
        Disjoint (nativeDeliveryCollar before T Y.far (s v 2)).cells old ∧
        (∀ j ≠ (2 : Fin 3), R.lower j ≤ (placedGridRoom mesh (coarse t)).lower j ∧
          (placedGridRoom mesh (coarse t)).upper j ≤ R.upper j) ∧
        (∀ j ≠ (2 : Fin 3), R.lower j + (margin : ℤ) ≤ land.lower j ∧ land.upper j + (margin : ℤ) ≤ R.upper j) ∧
        u 0 = u 1 ∧ (∀ j, need j ≤ widths j ∧ (M : ℕ) ∣ widths j ∧ f v j + widths j + (fat + slack) ≤ L v j) ∧
        ∃ N : ProjectedReceiverSite Q M a K gap height R occupied,
          N.axis = 2 ∧ N.side = s v 2 ∧ N.required = required := by
  obtain ⟨D, hD, solve⟩ := hQ.exists_startingNativeOwnerNode_with_padded_budget_three
  refine ⟨D, hD, fun M hM hDM => ?_⟩
  obtain ⟨minimum, periodicFat, hMin, solve⟩ := solve M hM hDM
  refine ⟨minimum, periodicFat, hMin, fun a ha hPhase => ?_⟩
  obtain ⟨K, fat, clear, hFat, hClr, solve⟩ := solve a ha hPhase
  refine ⟨K, fat, clear, hFat, hClr, ?_⟩
  intro gap height hGap hHeight ι J _ S level len start top F G f L s banned T pad minSpan turnMargin extra cut
    I own dir X coarse enlargement aperture landingDepth outerDepth margin need slack i t v Y anchor wing mesh travel required
    hFA hAT hAP hTurnP hFL hReserve hSize hSpan hTurn hLocal hLabel hBanned hOverlap hHeightL hLM hMM hRes hNear hHigh
  obtain ⟨lo, hi, z, w, u, hNest, hOut, hHiPhase, hLoPhase, hLo, hHi, hExactNear, hWidth, _, hPlane, hPL, hPU,
    hDep, hOld, hPlaced, hColDep, hSafe, hRoom, hLand, hSame, hOffsets, hN⟩ :=
      solve gap height hGap hHeight S level len start top F G f L s banned T pad minSpan turnMargin extra cut
        X coarse enlargement aperture landingDepth outerDepth margin need slack i hFA hAT hAP hTurnP hFL hReserve hSize
        hSpan hTurn hLocal hLabel hBanned hOverlap hHeightL hLM hMM hRes hNear hHigh
  exact ⟨lo, hi, z, w, u, hNest, hOut, hHiPhase, hLoPhase, hLo, hHi, hExactNear, hWidth, hPlane, hPL, hPU,
    hDep, hOld, hPlaced, hColDep, hSafe, hRoom, hLand, hSame, hOffsets, hN⟩

end ContinuousRectangleTilings
