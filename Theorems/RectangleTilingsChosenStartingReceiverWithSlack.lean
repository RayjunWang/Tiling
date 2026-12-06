import Theorems.RectangleTilingsStartingReceiverWidths
import Theorems.RectangleTilingsStartingCollarWidthSlack
import Theorems.RectangleTilingsStartingCornerWindow

/-! Choose actual starting collars after the ordinary wide landing is fixed. -/
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 18000
noncomputable section

namespace ContinuousRectangleTilings

open RectilinearNetworkSkeleton

/-- Select the three periodic starting-collar lengths from the actual
preceding endpoint atlas, preserving the native landing plane. The
rounded starting node then has a positive projected receiver at the
same corner as the ordinary native structure. -/
theorem TwoAxisCondition.exists_chosenStartingReceiver_withSlack_three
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
        (lo hi : Site 3) (wing : ℕ) (z : ℤ) (need : Fin 3 → ℕ) (slack margin : ℕ),
      let anchor := openCornerAnchor F s
      let R := openCornerBox anchor s lo hi
      let level := physicalChartCut anchor s 2 z
      let plain := nativeLandingChartBoxes .startingParked F R f L s (fun _ : Unit => (1 : Fin 3))
        (fun _ => X.native) (fun _ => X.far) wing level
      let domain := cohortCommonExterior R Finset.univ plain
      let oldLevels (j : Fin 3) := bentTrackChartLevels R plain j ∪ nativeRawPhysicalLevels anchor s f L j
      let old := (OpenCornerExteriorMode.startingParked.nativeObstacle anchor s f L : Set (Site 3)) ∪
        (X.native.bentTrackCells X.far 0 : Set (Site 3))
      let before := nativeBeforeLanding R (s 2) level
      let land := nativeLandingRoom R T wing X.far (s 2) level
      let free := nativeFreeCornerWindow R (s 2) margin
      0 < T → 0 < X.native.span → fat ≤ T → fat ≤ pad → fat ≤ f 1 →
      (∀ j, 0 < f j ∧ periodicFat ≤ f j ∧ periodicFat ≤ need j) →
      (∀ j, f j + need j + endpointAvoidanceWidth 24 M fat + (fat + slack) ≤ L j) →
      (∀ j, lo j ≤ 0) → (∀ j, (openCornerReach f L j : ℤ) + 1 ≤ hi j) →
      (L 2 : ℤ) + 1 ≤ z → z + ((a * M + gap : ℕ) : ℤ) ≤ hi 2 →
      (openCornerReach f L 0 : ℤ) ≤ cut →
      (∀ k, R.lower k + 1 ≤ (placedGridRoom T X.native.site).lower k ∧
        (placedGridRoom T X.native.site).upper k + 1 ≤ R.upper k) →
      (∀ k, R.lower k + 1 ≤ (placedGridRoom T X.far).lower k ∧
        (placedGridRoom T X.far).upper k + 1 ≤ R.upper k) →
      (∀ x ∈ old, if s 2 then level + 1 ≤ x 2 else x 2 + 1 < level) →
      R.lower 2 < level → level < R.upper 2 →
      (∀ j ≠ (2 : Fin 3), R.lower j < land.lower j ∧ land.upper j < R.upper j) →
      (placedGridRoom T X.far).IsNestedIn before →
      (T : ℤ) ≤ (nativeDeliveryEnd before T X.far (s 2)).2 - (nativeDeliveryEnd before T X.far (s 2)).1 →
      Disjoint (nativeDeliveryCollar before T X.far (s 2)).cells old →
      (∀ j x y, x ∈ oldLevels j → y ∈ oldLevels j → x < y → (fat : ℤ) ≤ y - x) →
      (∀ x ∈ bentTrackChartLevels R plain 2, if s 2 then R.lower 2 < x → ((a * M + gap : ℕ) : ℤ) ≤ x - R.lower 2
        else x < R.upper 2 → ((a * M + gap : ℕ) : ℤ) ≤ R.upper 2 - x) →
      (∀ t, if s 0 then R.lower 0 < (plain t).lower 0 else (plain t).upper 0 < R.upper 0) →
      0 < margin → (∀ j ≠ (2 : Fin 3), R.lower j + (margin : ℤ) ≤ R.upper j) →
      R.lower 0 + (margin : ℤ) ≤ land.lower 0 →
      ∃ w u : Fin 2 → ℕ, u 0 = u 1 ∧
        let C : StartingColumnCollar := ⟨anchor, s, f, L, w, u⟩
        let widths (j : Fin 3) := (![u 0, w 0, w 1] : Fin 3 → ℕ) j
        let sleeve := (nativeExitArm anchor s f L 1).finsetCells \ X.native.literalArmCore.finsetCells
        let V := (domain ∪ sleeve) \ ((C.extension 0).finsetCells ∪ (C.extension 1).finsetCells)
        (∀ j, need j ≤ widths j ∧ (M : ℕ) ∣ widths j ∧ f j + widths j + (fat + slack) ≤ L j) ∧
        (∀ j ≠ (2 : Fin 3), free.lower j = R.lower j ∧ free.upper j = R.lower j + (margin : ℤ)) ∧
        ∀ receiver : HalfOpenLatticeBox 3,
          (∀ j ≠ (2 : Fin 3), (((((22 * 22) ^ 3 + 27) * projectedOutletWindowWidth M a K gap : ℕ) : ℤ)) <
            min (free.upper j) (receiver.upper j) - max (free.lower j) (receiver.lower j)) →
          ∃ Y : ExteriorReceiver Q M a K gap R,
            Y.axis = 2 ∧ Y.reflected = s 2 ∧ Y.height = height ∧
            (∀ j ≠ (2 : Fin 3), receiver.lower j ≤ Y.frame.frame.box.lower j ∧
              Y.frame.frame.box.upper j ≤ receiver.upper j) ∧
            FiniteRegionTiling Q (V ∪ Y.output) ∧ finiteRegionCharge Q Y.output = -finiteRegionCharge Q V := by
  obtain ⟨D, hD, solve⟩ := hQ.exists_compiledStartingReceiver_three
  refine ⟨D, hD, fun M hM hDM => ?_⟩
  obtain ⟨minimum, periodicFat, hMin, solve⟩ := solve M hM hDM
  refine ⟨minimum, periodicFat, hMin, fun a ha hPhase => ?_⟩
  obtain ⟨K, fat, clear, hFat, hClear, solve⟩ := solve a ha hPhase
  refine ⟨K, fat, clear, hFat, hClear, ?_⟩
  intro gap height hg hH J _ banned T pad minSpan turnMargin extra F f L s cut X lo hi wing z need slack margin
    anchor R level plain domain oldLevels old before land free hT hSpan hFT hPad hF1 hF hReserve hLo hHi hZ hDepth
    hCut hNearSite hFarSite hBand hPL hPU hLand hRoom hRoomDepth hSafe hGrid hPlainDepth hStrict hMargin hWidth hMarginFit
  obtain ⟨w, u, hSame, hOffsets, hAvoid⟩ := X.exists_startingCollar_on_actualLanding_withSlack R wing fat slack level M need hReserve
  let C : StartingColumnCollar := ⟨anchor, s, f, L, w, u⟩
  have hWperiod (j : Fin 2) : periodicFat ≤ C.collarWidth j := by
    have h : j = 0 ∨ j = 1 := by omega
    rcases h with rfl | rfl
    · exact (hF 1).2.2.trans (hOffsets 1).1
    · exact (hF 2).2.2.trans (hOffsets 2).1
  have hRemainder := C.wrapperRemainder_widths_ge periodicFat (fun j => (hF j).2.1)
    hWperiod
    ((hF 0).2.2.trans (hOffsets 0).1)
  have hL (j : Fin 3) : f j ≤ L j := by have h := hReserve j; omega
  have hReach (j : Fin 3) : f j + (![u 0, w 0, w 1] : Fin 3 → ℕ) j ≤ openCornerReach f L j := by
    have h := (hOffsets j).2.2
    fin_cases j <;> simp [openCornerReach] at h ⊢ <;> omega
  have hW (j : Fin 3) : ((![f 0 + u 0, f 1 + w 0, f 2 + w 1] : Fin 3 → ℕ) j : ℤ) + 1 ≤ hi j := by
    have h := Int.ofNat_le.mpr (hReach j)
    have h' := hHi j
    fin_cases j <;> simp [Nat.cast_add] at h h' ⊢ <;> omega
  have h2 : (f 2 : ℤ) + w 1 + 1 ≤ z := by
    have h := (hOffsets 2).2.2
    change f 2 + w 1 + (fat + slack) ≤ L 2 at h
    omega
  have h2' : if s 2 then level + (f 2 : ℤ) + w 1 + 1 ≤ anchor 2 else anchor 2 + (f 2 : ℤ) + w 1 < level := by
    cases hs : s 2 <;> simp [level, physicalChartCut, hs] <;> omega
  have hNew := C.freeWrapper_farCutMargins lo hi z (a * M + gap) (by have h := hW 0; simpa [C, Nat.cast_add] using h)
    (by change (f 2 : ℤ) + w 1 ≤ z; omega) hDepth
  have hNewDepth : ∀ x ∈ bentTrackChartLevels R (X.startingLandingBoxes w u R wing level) 2,
      if s 2 then R.lower 2 < x → ((a * M + gap : ℕ) : ℤ) ≤ x - R.lower 2
      else x < R.upper 2 → ((a * M + gap : ℕ) : ℤ) ≤ R.upper 2 - x := by
    intro x hx
    simp only [bentTrackChartLevels, Finset.mem_insert, Finset.mem_biUnion, Finset.mem_univ, true_and,
      Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | ⟨t, ht⟩
    · exact hPlainDepth _ (by simp [bentTrackChartLevels])
    · exact hPlainDepth _ (by simp [bentTrackChartLevels])
    · cases t with
      | inl t =>
        have hh := hNew.2 x ht
        change (if s 2 then ((a * M + gap : ℕ) : ℤ) ≤ x - R.lower 2
          else ((a * M + gap : ℕ) : ℤ) ≤ R.upper 2 - x) at hh
        cases hs : s 2 <;> simp only [hs, Bool.false_eq_true, if_false, if_true] at hh ⊢ <;> exact fun _ => hh
      | inr t =>
        apply hPlainDepth x
        simp only [bentTrackChartLevels, Finset.mem_insert, Finset.mem_biUnion, Finset.mem_univ,
          true_and, Finset.mem_singleton]
        exact Or.inr (Or.inr ⟨t, ht⟩)
  have hNewBefore (t : StartingLandingIndex) :
      if s 0 then R.lower 0 < (X.startingLandingBoxes w u R wing level t).lower 0
      else (X.startingLandingBoxes w u R wing level t).upper 0 < R.upper 0 := by
    cases t with
    | inl _ => exact hNew.1
    | inr t => exact hStrict t
  have hFreeLevel : if s 2 then level + (f 2 : ℤ) + w 1 ≤ anchor 2 else anchor 2 + (f 2 : ℤ) + w 1 ≤ level := by
    cases hs : s 2 <;> simp [level, physicalChartCut, hs] <;> omega
  obtain ⟨hFreeNest, hFreePos, hFreeFace, hFreeCorners, hFree⟩ := X.startingFreeCornerWindow_geometry w u R wing level
    margin (Int.natCast_pos.mpr hMargin) hWidth hPL hPU hBand hMarginFit hFreeLevel
  refine ⟨w, u, hSame, hOffsets, hFreeCorners, ?_⟩
  intro receiver hOverlap
  exact solve gap height hg hH X w u lo hi wing level free receiver hSame (hOffsets 0).2.1 hRemainder
    hT hSpan hFT hPad hF1 (by have h := hReserve 0; omega) hL (fun j => (hF j).1) hLo
    hHi
    (by
      have h := (hOffsets 1).2.2
      change f 1 + w 0 + (fat + slack) ≤ L 1 at h
      omega)
    (by
      have h := (hOffsets 2).2.2
      change f 2 + w 1 + (fat + slack) ≤ L 2 at h
      omega)
    hW h2' hCut
    hNearSite hFarSite hBand hPL hPU hLand hRoom hRoomDepth hSafe hGrid hAvoid hNewDepth hNewBefore
    hFreeNest hFreePos hFreeFace (fun _ hx _ => hFree hx) hOverlap

end ContinuousRectangleTilings
