import Theorems.RectangleTilingsNativeDeliveryPositive
import Theorems.RectangleTilingsNativeLandingChart

/-! Positive native handoffs with wide period-grid delivery faces. -/

set_option autoImplicit false
set_option maxHeartbeats 3600000
set_option maxRecDepth 14000
noncomputable section

namespace ContinuousRectangleTilings

open RectilinearNetworkSkeleton

/-- The original tracks and their narrow-to-wide deliveries stay
physically open all the way to the enclosure's far face. A positive
outgoing packet can be arbitrarily widely spaced in a separate part of
that same face. The local aperture depends on at most two tracks. -/
theorem TwoAxisCondition.exists_positiveNativeLandingHandoff_three {P : Finset (Box 3)}
    (hP : TwoAxisCondition P) :
    ∃ D : ℕ, 0 < D ∧ ∀ (M : ℕ+) (_hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)),
      D ≤ (M : ℕ) → ∀ scaleFloor : ℕ,
      ∃ a K aperture clearance : ℕ, 0 < a ∧ scaleFloor ≤ a ∧ Nat.ModEq (M : ℕ) a 1 ∧
      2 ≤ aperture ∧ 0 < clearance ∧
      ∀ gap capDepth : ℕ, clearance ≤ gap → a * M + gap ≤ capDepth →
      let room (j : Fin 3) := if j = 2 then a * M + gap
        else 2 * (a * M + gap) + 2 * gap + K * (a * M + M + gap)
      ∀ {I J : Type} [Fintype I] [Fintype J] (banned : Fin 3 → Finset ℤ)
        (T pad minSpan turnMargin extra : ℕ) (mode : OpenCornerExteriorMode)
        (F : HalfOpenLatticeBox 3) (f L : Fin 3 → ℕ) (s : Fin 3 → Bool) (axis : I → Fin 3) (cut : I → ℤ)
        (X : ∀ t, FixedApertureBentExit J banned T pad minSpan turnMargin extra F f L s (axis t) (cut t))
        (lo hi : Site 3) (wing : ℕ) (z : ℤ),
      Fintype.card I ≤ 2 → aperture ≤ T → aperture ≤ pad → 0 < minSpan →
      (∀ t, mode.hasExit (axis t)) → Function.Injective axis →
      (∀ j, lo j = 0 ∨ lo j + (aperture : ℤ) ≤ 0) →
      (∀ j, aperture ≤ f j) → (∀ j, f j + aperture ≤ L j) →
      (∀ j, (openCornerReach f L j : ℤ) + (aperture : ℤ) ≤ hi j) →
      (∀ t, aperture ≤ (X t).native.span) →
      (∀ t, (openCornerReach f L (axis t) : ℤ) + (X t).native.span + 3 * (T : ℤ) + aperture ≤ hi (axis t)) →
      (∀ t, (openCornerReach f L (openCornerTurnAxis (axis t)) : ℤ) + (aperture : ℤ) ≤ cut t + (X t).turn) →
      (∀ t, cut t + (X t).turn + 3 * (T : ℤ) + aperture ≤ hi (openCornerTurnAxis (axis t))) →
      T ∣ wing →
      let anchor := openCornerAnchor F s
      let R := openCornerBox anchor s lo hi
      let p := physicalChartCut anchor s 2 z
      let before := nativeBeforeLanding R (s 2) p
      let land (t : I) := nativeLandingRoom R T wing (X t).far (s 2) p
      let boxes := nativeLandingChartBoxes mode F R f L s axis (fun t => (X t).native)
        (fun t => (X t).far) wing p
      let levels := bentTrackChartLevels R boxes
      let U := cohortCommonExterior R Finset.univ boxes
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
      ∃ Y : ExteriorReceiver P M a K gap R,
        Y.axis = 2 ∧ Y.reflected = s 2 ∧ Y.height = capDepth ∧
        FiniteRegionTiling P (U ∪ Y.output) ∧ finiteRegionCharge P Y.output = -finiteRegionCharge P U := by
  obtain ⟨D, hD, solve⟩ := hP.exists_positiveProjectedMarkedOutlet_three
  refine ⟨D, hD, fun M hM hDM scaleFloor => ?_⟩
  obtain ⟨minimum, _, solve⟩ := solve M hM hDM
  obtain ⟨a, hA, ha, hMod⟩ := exists_phaseOneScale_ge M (max minimum scaleFloor)
  obtain ⟨K, fat, clear, hFat, hClear, solve⟩ := solve a ((le_max_left _ _).trans hA) hMod ((32 * 32) ^ 3)
  let aperture := max 2 fat
  have h2 : 2 ≤ aperture := le_max_left _ _
  have hfa : fat ≤ aperture := le_max_right _ _
  have hAP : 0 < aperture := hFat.trans_le hfa
  refine ⟨a, K, aperture, clear, ha, (le_max_right _ _).trans hA, hMod, h2, hClear, ?_⟩
  intro gap capDepth hg hCap room I J _ _ banned T pad minSpan turnMargin extra mode F f L s axis cut
    X lo hi wing z hCount hT hPad hMin hAxis hAxisInj hLo hf hL hHi hSpan hSpanFit hTurnLo hTurnHi
    hWing anchor R p before land boxes levels U N hMesh hWindow hLand hWide hBefore hBand hCutL hCutU
    hSide hPair hRoom hDepth hSafe hPrivate
  have hTpos := hAP.trans_le hT
  have hAxis' (t : I) : axis t ≠ 2 := OpenCornerExteriorMode.hasExit_ne_vertical (hAxis t)
  have hJ (j : Fin 3) : lo j ≤ 0 := by
    have h := hLo j
    have hn := Int.natCast_nonneg aperture
    omega
  have hL' (j : Fin 3) : f j ≤ L j := (Nat.le_add_right _ _).trans (hL j)
  obtain ⟨_, hConn⟩ := fixedAperture_connectedNativeChart banned mode F f L s axis cut X lo hi aperture
    hTpos hMin hAP hPad (h2.trans hPad) hAxis hAxisInj hJ hf hL' hHi hSpan hSpanFit hTurnLo hTurnHi
  have hBigGap := nativeLandingChartLevels_gap banned T pad minSpan turnMargin extra mode F f L s axis cut X
    lo hi wing aperture z hTpos hT hPad hAxis' hLo hf hL hHi hSpan hSpanFit hTurnLo hTurnHi
    hWing hMesh hWindow hLand
  have hGap (j : Fin 3) (x y : ℤ) (hx : x ∈ levels j) (hy : y ∈ levels j) (hxy : x < y) :
      (fat : ℤ) ≤ y - x := (Int.ofNat_le.mpr hfa).trans (hBigGap j x y hx hy hxy)
  have hPos (j : Fin 3) : R.lower j < R.upper j := by
    have hl := hJ j
    have hu := hHi j
    have hp := Int.natCast_pos.mpr hAP
    have hn := Int.natCast_nonneg (openCornerReach f L j)
    rw [← sub_pos, openCornerBox_width]
    omega
  obtain ⟨C, hN, v, hv, hFace, hWidth⟩ := exists_nativeLanding_fatChart mode F R f L s axis
    (fun t => (X t).native) (fun t => (X t).far) wing p fat room hFat hCount hGap hWide hBefore hPos
      hTpos hConn hBand hCutL hCutU hSide hPair hRoom hDepth hSafe hPrivate
  exact solve gap capDepth hg hCap R C v 2 (s 2) hN Finset.sdiff_subset hv (hFace 2)
    (by simpa only [room, if_pos rfl] using hWidth 2)
    (fun j hj => by simpa only [room, if_neg hj, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] using hWidth j)

end ContinuousRectangleTilings
