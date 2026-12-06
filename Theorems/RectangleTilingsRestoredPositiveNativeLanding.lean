import Theorems.RectangleTilingsPositiveNativeLanding
import Theorems.RectangleTilingsSleeveFarFace
import Theorems.RectangleTilingsProjectedOverlapOutlet

/-! Positive native exterior with the original F/G lateral sleeves restored. -/
set_option autoImplicit false
set_option maxHeartbeats 5200000
set_option maxRecDepth 16000
noncomputable section

namespace ContinuousRectangleTilings

open RectilinearNetworkSkeleton

/-- The complete projected local complement includes the lateral shell of
each literal F/G arm. The two periodic literal cores remain open. The
outgoing packet can be placed within a later assigned coarse receiver. -/
theorem TwoAxisCondition.exists_positiveRestoredNativeLanding_three {P : Finset (Box 3)}
    (hP : TwoAxisCondition P) :
    ∃ D : ℕ, 0 < D ∧ ∀ (M : ℕ+) (_hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)),
      D ≤ (M : ℕ) → ∃ minimum : ℕ, 0 < minimum ∧
      ∀ a : ℕ, minimum ≤ a → Nat.ModEq (M : ℕ) a 1 →
      ∃ K aperture clearance : ℕ, 2 ≤ aperture ∧ 0 < clearance ∧
      ∀ gap capDepth : ℕ, clearance ≤ gap → a * M + gap ≤ capDepth →
      let room (j : Fin 3) := if j = 2 then a * M + gap else 0
      ∀ {I J : Type} [Fintype I] [Fintype J] (banned : Fin 3 → Finset ℤ)
        (T pad minSpan turnMargin extra : ℕ) (mode : OpenCornerExteriorMode)
        (F : HalfOpenLatticeBox 3) (f L : Fin 3 → ℕ) (s : Fin 3 → Bool) (axis : I → Fin 3) (cut : I → ℤ)
        (X : ∀ t, FixedApertureBentExit J banned T pad minSpan turnMargin extra F f L s (axis t) (cut t))
        (lo hi : Site 3) (wing : ℕ) (z : ℤ),
      Fintype.card I ≤ 2 → aperture ≤ T → aperture ≤ pad → 0 < minSpan →
      (∀ j, mode.hasExit j ↔ ∃ t, axis t = j) → Function.Injective axis →
      (∀ j, lo j = 0 ∨ lo j + (aperture : ℤ) ≤ 0) →
      (∀ j, aperture ≤ f j) → (∀ j, f j + aperture ≤ L j) →
      (∀ j, (openCornerReach f L j : ℤ) + (aperture : ℤ) ≤ hi j) →
      (∀ t, aperture ≤ (X t).native.span) →
      (∀ t, (openCornerReach f L (axis t) : ℤ) + (X t).native.span + 3 * (T : ℤ) + aperture ≤ hi (axis t)) →
      (∀ t, (openCornerReach f L (openCornerTurnAxis (axis t)) : ℤ) + (aperture : ℤ) ≤ cut t + (X t).turn) →
      (∀ t, cut t + (X t).turn + 3 * (T : ℤ) + aperture ≤ hi (openCornerTurnAxis (axis t))) →
      (∀ t, (openCornerReach f L (openCornerTurnAxis (axis t)) : ℤ) ≤ cut t) →
      (f 2 : ℤ) < z → T ∣ wing →
      let anchor := openCornerAnchor F s
      let R := openCornerBox anchor s lo hi
      let p := physicalChartCut anchor s 2 z
      let before := nativeBeforeLanding R (s 2) p
      let land (t : I) := nativeLandingRoom R T wing (X t).far (s 2) p
      let boxes := nativeLandingChartBoxes mode F R f L s axis (fun t => (X t).native)
        (fun t => (X t).far) wing p
      let levels := bentTrackChartLevels R boxes
      let U := cohortCommonExterior R Finset.univ boxes
      let sleeves := Finset.univ.biUnion fun t =>
        (nativeExitArm anchor s f L (axis t)).finsetCells \ (X t).native.literalArmCore.finsetCells
      let V := U ∪ sleeves
      let N := (mode.nativeObstacle anchor s f L : Set (Site 3)) ∪
        {x | ∃ t, x ∈ (X t).native.bentTrackCells (X t).far (openCornerTurnAxis (axis t))}
      ((T : ℤ) ∣ p) → nativeMeshWindow hi f L aperture 2 z →
      (∀ t j, j ≠ (2 : Fin 3) →
        let oriented (x : ℤ) := if s j then anchor j - x else x - anchor j
        nativeMeshWindow hi f L aperture j (oriented ((land t).lower j)) ∧
        nativeMeshWindow hi f L aperture j (oriented ((land t).upper j))) →
      (∀ j x, x ∈ levels j → if s j then R.lower j < x → (room j : ℤ) ≤ x - R.lower j
        else x < R.upper j → (room j : ℤ) ≤ R.upper j - x) →
      (∀ t, if s 0 then R.lower 0 < (boxes t).lower 0 else (boxes t).upper 0 < R.upper 0) →
      (∀ x ∈ N, if s 2 then p + 1 ≤ x 2 else x 2 + 1 < p) →
      R.lower 2 < p → p < R.upper 2 →
      (∀ t j, j ≠ (2 : Fin 3) → R.lower j < (land t).lower j ∧ (land t).upper j < R.upper j) →
      (Pairwise fun t u => (land t).SeparatedBy (land u) 1) →
      (∀ t, (placedGridRoom T (X t).far).IsNestedIn before) →
      (∀ t, (T : ℤ) ≤ (nativeDeliveryEnd before T (X t).far (s 2)).2 -
        (nativeDeliveryEnd before T (X t).far (s 2)).1) →
      (∀ t, Disjoint (nativeDeliveryCollar before T (X t).far (s 2)).cells N) →
      (Pairwise fun t u => ∃ j ≠ (2 : Fin 3), (X t).far j ≠ (X u).far j) →
      ∀ freeWindow receiver : HalfOpenLatticeBox 3,
      freeWindow.IsNestedIn R →
      (∀ j, freeWindow.lower j < freeWindow.upper j) →
      (if s 2 then freeWindow.lower 2 = R.lower 2 else freeWindow.upper 2 = R.upper 2) →
      (∀ x ∈ freeWindow.finsetCells, (if s 2 then x 2 = R.lower 2 else x 2 + 1 = R.upper 2) →
        x ∈ U) →
      (∀ j ≠ (2 : Fin 3), (((((32 * 32) ^ 3 + 54) * projectedOutletWindowWidth M a K gap : ℕ) : ℤ)) <
        min (freeWindow.upper j) (receiver.upper j) - max (freeWindow.lower j) (receiver.lower j)) →
      ∃ Y : ExteriorReceiver P M a K gap R,
        Y.axis = 2 ∧ Y.reflected = s 2 ∧ Y.height = capDepth ∧
        (∀ j ≠ (2 : Fin 3), receiver.lower j ≤ Y.frame.frame.box.lower j ∧
          Y.frame.frame.box.upper j ≤ receiver.upper j) ∧
        FiniteRegionTiling P (V ∪ Y.output) ∧ finiteRegionCharge P Y.output = -finiteRegionCharge P V := by
  obtain ⟨D, hD, solve⟩ := hP.exists_positiveProjectedOverlapOutlet_three
  refine ⟨D, hD, fun M hM hDM => ?_⟩
  obtain ⟨minimum, hMinA, solve⟩ := solve M hM hDM
  refine ⟨minimum, hMinA, fun a ha hMod => ?_⟩
  obtain ⟨K, fat, clear, hFat, hClear, solve⟩ :=
    solve a ha hMod ((32 * 32) ^ 3 + 54)
  let aperture := max 2 fat
  have h2 : 2 ≤ aperture := le_max_left _ _
  have hfa : fat ≤ aperture := le_max_right _ _
  have hAP : 0 < aperture := hFat.trans_le hfa
  refine ⟨K, aperture, clear, h2, hClear, ?_⟩
  intro gap capDepth hg hCap room I J _ _ banned T pad minSpan turnMargin extra mode F f L s axis cut
    X lo hi wing z hCount hT hPad hMin hTag hAxisInj hLo hf hL hHi hSpan hSpanFit hTurnLo hTurnHi
    hCut hZ hWing anchor R p before land boxes levels U sleeves V N hMesh hWindow hLand hWide hBefore
    hBand hCutL hCutU hSide hPair hRoom hDepth hSafe hPrivate freeWindow receiver
    hFreeNest hFreePos hFreeFace hFree hOverlap
  have hTpos := hAP.trans_le hT
  have hAxis (t : I) : mode.hasExit (axis t) := (hTag (axis t)).mpr ⟨t, rfl⟩
  have hAxis' (t : I) : axis t ≠ 2 := OpenCornerExteriorMode.hasExit_ne_vertical (hAxis t)
  have hJ (j : Fin 3) : lo j ≤ 0 := by
    have h := hLo j
    have hn := Int.natCast_nonneg aperture
    omega
  have hL' (j : Fin 3) : f j ≤ L j := (Nat.le_add_right _ _).trans (hL j)
  obtain ⟨_, hConn⟩ := fixedAperture_connectedNativeChart banned mode F f L s axis cut X lo hi aperture
    hTpos hMin hAP hPad (h2.trans hPad) hAxis hAxisInj hJ hf hL' hHi hSpan hSpanFit hTurnLo hTurnHi
  have hBigGap := nativeLandingChartLevels_withRaw_gap banned T pad minSpan turnMargin extra mode F f L s axis cut X
    lo hi wing aperture z hTpos hT hPad hAxis' hLo hf hL hHi hSpan hSpanFit hTurnLo hTurnHi
    hWing hMesh hWindow hLand
  have hGap (j : Fin 3) (x y : ℤ) (hx : x ∈ levels j) (hy : y ∈ levels j) (hxy : x < y) :
      (fat : ℤ) ≤ y - x :=
    (Int.ofNat_le.mpr hfa).trans (hBigGap j x y (Finset.mem_union_left _ hx) (Finset.mem_union_left _ hy) hxy)
  have hPos (j : Fin 3) : R.lower j < R.upper j := by
    have hl := hJ j
    have hu := hHi j
    have hp := Int.natCast_pos.mpr hAP
    have hn := Int.natCast_nonneg (openCornerReach f L j)
    rw [← sub_pos, openCornerBox_width]
    omega
  obtain ⟨C, hN, hGrid, _⟩ := exists_nativeLanding_fatChart_with_cells mode F R f L s axis
    (fun t => (X t).native) (fun t => (X t).far) wing p fat room hFat hCount hGap hWide hBefore hPos
      hTpos hConn hBand hCutL hCutU hSide hPair hRoom hDepth hSafe hPrivate
  have hHi' (j : Fin 3) : (openCornerReach f L j : ℤ) + 1 ≤ hi j := by
    have h := hHi j
    have hp := Int.natCast_pos.mpr hAP
    omega
  have hLevel : if s 2 then p ≤ anchor 2 - 1 - (f 2 : ℤ) else anchor 2 + (f 2 : ℤ) < p := by
    cases hs : s 2 <;> simp [p, physicalChartCut, hs] <;> omega
  obtain ⟨A, hCountA, hKeep⟩ := exists_restoredNativeLandingChart banned mode F f L s axis cut X lo hi wing p fat
    hFat (hfa.trans hT) (hfa.trans hPad) (hfa.trans (hf 1)) ((Nat.add_le_add_left hfa _).trans (hL 0))
    hL' hJ hHi' hCut hLevel hAxisInj hTag C hGrid
      (fun j x y hx hy hxy => (Int.ofNat_le.mpr hfa).trans (hBigGap j x y hx hy hxy))
  have hNA : A.count ≤ (32 * 32) ^ 3 + 54 := by omega
  have hReach (j : Fin 3) : f j ≤ openCornerReach f L j := by
    fin_cases j
    · exact hL' 0
    · simp [openCornerReach]
    · exact hL' 2
  have hOutside : sleeves ⊆ R.finsetCells := by
    intro x hx
    obtain ⟨t, _, ht⟩ := Finset.mem_biUnion.mp hx
    have hp := (Finset.mem_sdiff.mp ht).1
    rw [nativeExitArm, mem_openCornerBox] at hp
    rw [mem_openCornerBox]
    intro j
    have hl := hJ j
    have hu := hHi' j
    have hr := Int.ofNat_le.mpr (hReach j)
    obtain ⟨h1, h2⟩ := hp j
    constructor
    · by_cases he : j = axis t
      · simp only [if_pos he] at h1
        by_cases hh : axis t = 0
        · simp only [if_pos hh] at h1
          exact hl.trans ((Int.natCast_nonneg _).trans h1)
        · simp only [if_neg hh] at h1
          exact hl.trans ((Int.natCast_nonneg _).trans h1)
      · simp only [if_neg he] at h1
        omega
    · by_cases he : j = axis t
      · simp only [if_pos he] at h2
        rw [← he] at h2
        omega
      · simp only [if_neg he] at h2
        omega
  have hV : V ⊆ R.finsetCells :=
    Finset.union_subset Finset.sdiff_subset hOutside
  have hUpper : (f 2 : ℤ) < hi 2 := by
    have h := hHi' 2
    have hh := Int.ofNat_le.mpr (hReach 2)
    omega
  have hNoFace := nativeExitArm_cells_strictly_before_farFace anchor s f L lo hi axis
    (fun t => (X t).native.literalArmCore) hAxis' hUpper
  have hDepthA (v : Fin A.count)
      (hv : if s 2 then (A.cell v).lower 2 = R.lower 2 else (A.cell v).upper 2 = R.upper 2) :
      ((a * M + gap : ℕ) : ℤ) ≤ (A.cell v).upper 2 - (A.cell v).lower 2 := by
    obtain ⟨u, he⟩ := C.farFaceCells_of_preserved_union A (Int.natCast_pos.mpr hFat) R 2 (s 2) hKeep hNoFace v hv
    rw [he] at hv ⊢
    exact C.far_face_depth_of_grid levels hGrid R 2 (s 2) (a * M + gap)
      (fun x hx => by simpa only [room, if_pos rfl] using hWide 2 x hx) u hv
  exact solve gap capDepth hg hCap R A freeWindow receiver 2 (s 2) hNA hV hFreeNest hFreePos hFreeFace
    (fun x hx hxF => Finset.mem_union_left _ (hFree x hx hxF)) hDepthA
    (fun j hj => ((Int.ofNat_le.mpr (Nat.mul_le_mul_right _ hNA)).trans_lt (hOverlap j hj)))

end ContinuousRectangleTilings
