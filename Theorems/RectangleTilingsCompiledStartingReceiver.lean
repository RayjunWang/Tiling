import Theorems.RectangleTilingsPositiveStartingLanding
import Theorems.RectangleTilingsStartingCollarActualDomain
import Theorems.RectangleTilingsStartingCollarGridGaps
import Theorems.RectangleTilingsSleeveFarFace

/-! Compile the literal projected starting node through its assigned outer receiver face. -/
set_option autoImplicit false
set_option maxHeartbeats 5400000
noncomputable section

namespace ContinuousRectangleTilings

open RectilinearNetworkSkeleton

/-- A fixed-size native chart is built from the actual starting-node
geometry. The original G shoulder and both face collars are accounted
for before exporting the remaining projected charge. -/
theorem TwoAxisCondition.exists_compiledStartingReceiver_three
    {P : Finset (Box 3)} (hP : TwoAxisCondition P) :
    ∃ D : ℕ, 0 < D ∧ ∀ (M : ℕ+) (_hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)),
      D ≤ (M : ℕ) → ∃ minimum periodicFat : ℕ, 0 < minimum ∧
      ∀ a : ℕ, minimum ≤ a → Nat.ModEq (M : ℕ) a 1 →
      ∃ K fat clear : ℕ, 0 < fat ∧ 0 < clear ∧
      ∀ gap height : ℕ, clear ≤ gap → a * M + gap ≤ height →
      ∀ {J : Type} [Fintype J] {banned : Fin 3 → Finset ℤ}
        {T pad minSpan turnMargin extra : ℕ} {F : HalfOpenLatticeBox 3} {f L : Fin 3 → ℕ}
        {s : Fin 3 → Bool} {cut : ℤ}
        (X : FixedApertureBentExit J banned T pad minSpan turnMargin extra F f L s 1 cut)
        (w u : Fin 2 → ℕ) (lo hi : Site 3) (wing : ℕ) (level : ℤ)
        (freeWindow receiver : HalfOpenLatticeBox 3),
      let anchor := openCornerAnchor F s
      let C : StartingColumnCollar := ⟨anchor, s, f, L, w, u⟩
      let R := openCornerBox anchor s lo hi
      let box := X.startingLandingBoxes w u R wing level
      let levels := bentTrackChartLevels R box
      let U := cohortCommonExterior R Finset.univ box
      let plain := nativeLandingChartBoxes .startingParked F R f L s (fun _ : Unit => (1 : Fin 3))
        (fun _ => X.native) (fun _ => X.far) wing level
      let domain := cohortCommonExterior R Finset.univ plain
      let arm := nativeExitArm anchor s f L 1
      let sleeve := arm.finsetCells \ X.native.literalArmCore.finsetCells
      let ext := (C.extension 0).finsetCells ∪ (C.extension 1).finsetCells
      let V := (domain ∪ sleeve) \ ext
      let before := nativeBeforeLanding R (s 2) level
      let old := (OpenCornerExteriorMode.startingParked.nativeObstacle anchor s f L : Set (Site 3)) ∪
        (X.native.bentTrackCells X.far 0 : Set (Site 3))
      let raw (j : Fin 3) := nativeRawPhysicalLevels anchor s f L j
      let oldLevels (j : Fin 3) := bentTrackChartLevels R plain j ∪ raw j
      u 0 = u 1 → (M : ℕ) ∣ u 0 →
      (∀ k j, (periodicFat : ℤ) ≤ (C.wrapperRemainder k).upper j - (C.wrapperRemainder k).lower j) →
      0 < T → 0 < X.native.span → fat ≤ T → fat ≤ pad → fat ≤ f 1 → f 0 + fat ≤ L 0 →
      (∀ j, f j ≤ L j) → (∀ j, 0 < f j) → (∀ j, lo j ≤ 0) →
      (∀ j, (openCornerReach f L j : ℤ) + 1 ≤ hi j) → f 1 + w 0 ≤ L 1 → f 2 + w 1 ≤ L 2 →
      (∀ j, ((![f 0 + u 0, f 1 + w 0, f 2 + w 1] : Fin 3 → ℕ) j : ℤ) + 1 ≤ hi j) →
      (if s 2 then level + (f 2 : ℤ) + w 1 + 1 ≤ anchor 2 else anchor 2 + (f 2 : ℤ) + w 1 < level) →
      (openCornerReach f L 0 : ℤ) ≤ cut →
      (∀ k, R.lower k + 1 ≤ (placedGridRoom T X.native.site).lower k ∧
        (placedGridRoom T X.native.site).upper k + 1 ≤ R.upper k) →
      (∀ k, R.lower k + 1 ≤ (placedGridRoom T X.far).lower k ∧
        (placedGridRoom T X.far).upper k + 1 ≤ R.upper k) →
      (∀ x ∈ old, if s 2 then level + 1 ≤ x 2 else x 2 + 1 < level) →
      R.lower 2 < level → level < R.upper 2 →
      (∀ j ≠ (2 : Fin 3), R.lower j < (nativeLandingRoom R T wing X.far (s 2) level).lower j ∧
        (nativeLandingRoom R T wing X.far (s 2) level).upper j < R.upper j) →
      (placedGridRoom T X.far).IsNestedIn before →
      (T : ℤ) ≤ (nativeDeliveryEnd before T X.far (s 2)).2 - (nativeDeliveryEnd before T X.far (s 2)).1 →
      Disjoint (nativeDeliveryCollar before T X.far (s 2)).cells old →
      (∀ j x y, x ∈ oldLevels j → y ∈ oldLevels j → x < y → (fat : ℤ) ≤ y - x) →
      (∀ j p, p ∈ oldLevels j → (fat : ℤ) <
        |physicalChartCut anchor s j ((f j : ℤ) + (![u 0, w 0, w 1] : Fin 3 → ℕ) j) - p|) →
      (∀ x ∈ levels 2, if s 2 then R.lower 2 < x → ((a * M + gap : ℕ) : ℤ) ≤ x - R.lower 2
        else x < R.upper 2 → ((a * M + gap : ℕ) : ℤ) ≤ R.upper 2 - x) →
      (∀ t, if s 0 then R.lower 0 < (box t).lower 0 else (box t).upper 0 < R.upper 0) →
      freeWindow.IsNestedIn R → (∀ j, freeWindow.lower j < freeWindow.upper j) →
      (if s 2 then freeWindow.lower 2 = R.lower 2 else freeWindow.upper 2 = R.upper 2) →
      (∀ x ∈ freeWindow.finsetCells, (if s 2 then x 2 = R.lower 2 else x 2 + 1 = R.upper 2) → x ∈ U) →
      (∀ j ≠ (2 : Fin 3), (((((22 * 22) ^ 3 + 27) * projectedOutletWindowWidth M a K gap : ℕ) : ℤ)) <
        min (freeWindow.upper j) (receiver.upper j) - max (freeWindow.lower j) (receiver.lower j)) →
      ∃ Y : ExteriorReceiver P M a K gap R,
        Y.axis = 2 ∧ Y.reflected = s 2 ∧ Y.height = height ∧
        (∀ j ≠ (2 : Fin 3), receiver.lower j ≤ Y.frame.frame.box.lower j ∧
          Y.frame.frame.box.upper j ≤ receiver.upper j) ∧
        FiniteRegionTiling P (V ∪ Y.output) ∧ finiteRegionCharge P Y.output = -finiteRegionCharge P V := by
  obtain ⟨D, hD, solve⟩ := hP.exists_startingReceiver_three
  refine ⟨D, hD, fun M hM hDM => ?_⟩
  obtain ⟨minimum, periodicFat, hMin, solve⟩ := solve M hM hDM
  refine ⟨minimum, periodicFat, hMin, fun a ha haM => ?_⟩
  obtain ⟨K, fat, clear, hFat, hClear, solve⟩ := solve a ha haM ((22 * 22) ^ 3 + 27)
  refine ⟨K, fat, clear, hFat, hClear, ?_⟩
  intro gap height hg hh J _ banned T pad minSpan turnMargin extra F f L s cut X w u lo hi wing level freeWindow receiver
    anchor C R box levels U plain domain arm sleeve ext V before old raw oldLevels hSame hPeriod hPeriodFat
    hT hSpan hFatT hPad hy hx hL hf hLo hHi hY hZ hW hLevel hTurn hNative hFar hBand hCutL hCutU hSide
    hRoom hDepth hSafe hOldGrid hAvoid hEndGap hBefore hWindow hPos hFace hFree hOverlap
  let room (j : Fin 3) := if j = 2 then a * M + gap else 0
  have hWide (j : Fin 3) (x : ℤ) (hp : x ∈ levels j) :
      if s j then R.lower j < x → (room j : ℤ) ≤ x - R.lower j
      else x < R.upper j → (room j : ℤ) ≤ R.upper j - x := by
    by_cases hj : j = 2
    · subst j
      exact hEndGap x hp
    · cases hs : s j <;> simp only [room, if_neg hj, Nat.cast_zero, Bool.false_eq_true, if_false, if_true] <;> omega
  have hGap := X.startingLandingLevels_gap w u R wing fat level hOldGrid hAvoid
  obtain ⟨B, hCountB, hGrid, _⟩ := X.exists_startingLandingFatChart w u lo hi wing fat level
    hT hSpan hFat hL hf hLo hHi hY hZ hW hLevel room hNative hFar hBand hCutL hCutU hSide hRoom hDepth hSafe
    (fun j x y hx hy => hGap j x y (Finset.mem_union_left _ hx) (Finset.mem_union_left _ hy)) hWide hBefore
  have hLevel' : if s 2 then level ≤ anchor 2 - 1 - (f 2 : ℤ) else anchor 2 + (f 2 : ℤ) < level := by
    have hw := Int.natCast_nonneg (w 1)
    cases hs : s 2 <;> simp [hs] at hLevel ⊢ <;> omega
  obtain ⟨A, hCountA, hKeep⟩ := X.exists_restoredStartingLandingChart w u lo hi wing fat level
    hFat hFatT hPad hy hx hL hLo hHi hTurn hLevel' B hGrid hGap
  have hSubW : C.freeWrapper.finsetCells ⊆ domain := by
    have hLevel'' : if s 2 then level + (f 2 : ℤ) + w 1 ≤ anchor 2 else anchor 2 + (f 2 : ℤ) + w 1 ≤ level := by
      cases hs : s 2 <;> simp [hs] at hLevel ⊢ <;> omega
    exact X.freeWrapper_subset_originalNativeDomain w u lo hi wing level hT hL hLo hY
      (fun j => by have h := hW j; omega) hLevel''
  have hAS : Disjoint domain sleeve := by
    apply Finset.disjoint_left.mpr
    intro x hd hs
    change x ∈ (cohortCommonExterior R Finset.univ (nativeLandingChartBoxes .startingParked F R f L s
      (fun _ : Unit => (1 : Fin 3)) (fun _ => X.native) (fun _ => X.far) wing level) : Set (Site 3)) at hd
    rw [nativeLandingChart_remove_exact, nativeBentChart_remove_exact] at hd
    apply hd.1.2
    apply Or.inl
    change x ∈ OpenCornerExteriorMode.startingParked.nativeObstacle anchor s f L
    have hTag (j : Fin 3) : OpenCornerExteriorMode.startingParked.hasExit j ↔ ∃ _ : Unit, (1 : Fin 3) = j := by
      fin_cases j <;> simp [OpenCornerExteriorMode.hasExit]
    rw [OpenCornerExteriorMode.nativeObstacle_eq_terminals_union_arms .startingParked anchor s f L hL
      (fun _ : Unit => (1 : Fin 3)) hTag]
    exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨(), Finset.mem_univ _, (Finset.mem_sdiff.mp hs).1⟩)
  have hArmR : sleeve ⊆ R.finsetCells := by
    intro x h
    have hs := (Finset.mem_sdiff.mp h).1
    change x ∈ (nativeExitArm anchor s f L 1).finsetCells at hs
    rw [nativeExitArm, mem_openCornerBox] at hs
    apply (mem_openCornerBox _ _ _ _ _).mpr
    intro j
    have hh := hHi j
    have hlow := hLo j
    have hLen := Int.ofNat_le.mpr (hL j)
    have hlj := hs j
    by_cases hj : j = 1
    · subst j
      simp at hlj
      exact ⟨by omega, by omega⟩
    · simp [hj] at hlj
      have hR : f j ≤ openCornerReach f L j := by fin_cases j <;> simp [openCornerReach, hL]
      have hR' := Int.ofNat_le.mpr hR
      exact ⟨hlow.trans hlj.1, by omega⟩
  have hF2 : (f 2 : ℤ) < hi 2 := by
    have hh := hHi 2
    have hp := Int.ofNat_le.mpr (hL 2)
    simp [openCornerReach] at hh
    omega
  have hNoFace := nativeExitArm_cells_strictly_before_farFace anchor s f L lo hi
    (fun _ : Unit => (1 : Fin 3)) (fun _ => X.native.literalArmCore)
    (fun _ => (show (1 : Fin 3) ≠ 2 by decide)) hF2
  have hNoFace' : ∀ x ∈ sleeve, if s 2 then R.lower 2 < x 2 else x 2 + 1 < R.upper 2 := by
    simpa only [Finset.mem_biUnion, Finset.mem_univ, true_and, exists_const, sleeve, arm] using hNoFace
  have hDeep (v : Fin A.count)
      (hv : if s 2 then (A.cell v).lower 2 = R.lower 2 else (A.cell v).upper 2 = R.upper 2) :
      ((a * M + gap : ℕ) : ℤ) ≤ (A.cell v).upper 2 - (A.cell v).lower 2 := by
    obtain ⟨q, hq⟩ := B.farFaceCells_of_preserved_union A (Int.natCast_pos.mpr hFat) R 2 (s 2) hKeep hNoFace' v hv
    rw [hq] at hv ⊢
    exact B.far_face_depth_of_grid levels hGrid R 2 (s 2) (a * M + gap) hEndGap q hv
  have hExact : U = domain \ C.freeWrapper.finsetCells := X.startingLandingExterior_eq_sdiff w u R wing level
  have hFree' (x : Site 3) (hx : x ∈ freeWindow.finsetCells)
      (hf : if s 2 then x 2 = R.lower 2 else x 2 + 1 = R.upper 2) :
      x ∈ domain \ C.freeWrapper.finsetCells := by
    rw [← hExact]
    exact hFree x hx hf
  have hNA : A.count ≤ (22 * 22) ^ 3 + 27 := by omega
  clear hKeep hCountA
  revert A hNA hDeep
  change cohortCommonExterior (openCornerBox (openCornerAnchor F s) s lo hi) Finset.univ
    (X.startingLandingBoxes w u (openCornerBox (openCornerAnchor F s) s lo hi) wing level) = _ at hExact
  rw [hExact]
  intro A hDeep hNA
  exact solve gap height hg hh C domain sleeve R A freeWindow receiver 2 (s 2)
    hSame hPeriod hPeriodFat hSubW (C.extensions_subset_freeWrapper hSame) hAS Finset.sdiff_subset hArmR
    hNA hWindow hPos hFace (fun x hx hf => Finset.mem_union_left _ (hFree' x hx hf)) hDeep
    (fun j hj => (Int.ofNat_le.mpr (Nat.mul_le_mul_right _ hNA)).trans_lt (hOverlap j hj))

end ContinuousRectangleTilings
