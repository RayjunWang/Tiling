import Theorems.RectangleTilingsNativeCoreDeliveryChart

/-! Positive native handoff with the upright core deliveries left open. -/

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 14000
noncomputable section

namespace ContinuousRectangleTilings

open RectilinearNetworkSkeleton

/-- Recover the actual connected unextended chart and the contained
far rooms using the literal native placement budgets. -/
theorem fixedAperture_connectedNativeChart {I J : Type} [Fintype I] [Fintype J]
    (banned : Fin 3 → Finset ℤ) {T pad minSpan turnMargin extra : ℕ}
    (mode : OpenCornerExteriorMode) (F : HalfOpenLatticeBox 3) (f L : Fin 3 → ℕ)
    (s : Fin 3 → Bool) (axis : I → Fin 3) (cut : I → ℤ)
    (X : ∀ t, FixedApertureBentExit J banned T pad minSpan turnMargin extra F f L s (axis t) (cut t))
    (lo hi : Site 3) (fat : ℕ) (hT : 0 < T) (hMin : 0 < minSpan)
    (hFat : 0 < fat) (hPad : fat ≤ pad) (hPad2 : 2 ≤ pad)
    (hAxis : ∀ t, mode.hasExit (axis t)) (hAxisInj : Function.Injective axis)
    (hLo : ∀ j, lo j ≤ 0) (hf : ∀ j, fat ≤ f j) (hL : ∀ j, f j ≤ L j)
    (hHi : ∀ j, (openCornerReach f L j : ℤ) + (fat : ℤ) ≤ hi j)
    (hSpan : ∀ t, fat ≤ (X t).native.span)
    (hSpanFit : ∀ t, (openCornerReach f L (axis t) : ℤ) + (X t).native.span + 3 * (T : ℤ) + fat ≤ hi (axis t))
    (hTurnLo : ∀ t, let j := openCornerTurnAxis (axis t)
      (openCornerReach f L j : ℤ) + (fat : ℤ) ≤ cut t + (X t).turn)
    (hTurnHi : ∀ t, let j := openCornerTurnAxis (axis t)
      cut t + (X t).turn + 3 * (T : ℤ) + fat ≤ hi j) :
    let a := openCornerAnchor F s
    let A := openCornerBox a s lo hi
    (∀ t, (placedGridRoom T (X t).far).IsNestedIn A) ∧
    RegionPathConnected WireGridAdjacent (A.cells \
      ((mode.nativeObstacle a s f L : Set (Site 3)) ∪
        {x | ∃ t, x ∈ (X t).native.bentTrackCells (X t).far (openCornerTurnAxis (axis t))})) := by
  intro a A
  have hAxis' (t : I) : axis t ≠ 2 := OpenCornerExteriorMode.hasExit_ne_vertical (hAxis t)
  have hHi' (j : Fin 3) : (openCornerReach f L j : ℤ) + 1 ≤ hi j := by
    have h := hHi j
    omega
  have hInside (t : I) := (X t).detourEnvelope_budget lo hi fat hFat hPad hLo hL hHi
    (hSpan t) (hSpanFit t) (hTurnLo t) (hTurnHi t)
  have hRoom (t : I) : (placedGridRoom T (X t).far).IsNestedIn A := by
    intro j
    have hb := (hInside t).2 _ (Or.inr rfl) j
    change A.lower j + 1 ≤ (placedGridRoom T (X t).far).lower j ∧
      (placedGridRoom T (X t).far).upper j + 1 ≤ A.upper j at hb
    have hw : (placedGridRoom T (X t).far).upper j - (placedGridRoom T (X t).far).lower j =
      3 * (T : ℤ) := by simp [placedGridRoom]
    have ht : (0 : ℤ) ≤ T := Int.natCast_nonneg _
    exact ⟨by omega, by omega, by omega⟩
  refine ⟨hRoom, ?_⟩
  have hVertical : Pairwise (fun t u : I =>
      (placedGridRoom T (X t).native.site).upper 2 + 2 ≤ (placedGridRoom T (X u).native.site).lower 2 ∨
      (placedGridRoom T (X u).native.site).upper 2 + 2 ≤ (placedGridRoom T (X t).native.site).lower 2) := by
    have kind (j : Fin 3) (hj : j ≠ 2) : j = 0 ∨ j = 1 := by fin_cases j <;> simp_all
    intro t u htu
    rcases kind (axis t) (hAxis' t) with ht | ht <;>
      rcases kind (axis u) (hAxis' u) with hu | hu
    · exact False.elim (htu (hAxisInj (ht.trans hu.symm)))
    · exact fixedApertureBentExit_vertical_separated (X t) (X u) ht hu hPad2
    · exact (fixedApertureBentExit_vertical_separated (X u) (X t) hu ht hPad2).symm
    · exact False.elim (htu (hAxisInj (ht.trans hu.symm)))
  have make (t : I) := (X t).native.exists_bentTrack_detourEnvelope (X t).far (openCornerTurnAxis (axis t))
    (openCornerTurnAxis_ne_vertical _).symm (hAxis' t).symm (openCornerTurnAxis_ne _)
    (X t).same hT
  choose envelope hPos hFace hLowEq hHighEq hObs hLower hUpper hNest using make
  have hLow (t : I) : (envelope t).lower 2 < (placedGridRoom T (X t).native.site).lower 2 := by rw [hLowEq]; omega
  have hHigh (t : I) : (placedGridRoom T (X t).native.site).upper 2 < (envelope t).upper 2 := by rw [hHighEq]; omega
  have hSep : Pairwise (fun t u : I => Disjoint (envelope t).cells (envelope u).cells) := by
    intro t u htu
    apply Set.disjoint_left.mpr
    intro x ht hu
    have h₁ := ht 2
    have h₂ := hu 2
    rw [hLowEq, hHighEq] at h₁ h₂
    rcases hVertical htu with h | h <;> omega
  exact localOpenCorner_bentTrackExterior_connected mode F s f L T minSpan extra lo hi hT hMin
    hL (fun j => hFat.trans_le (hf j)) hLo hHi' axis hAxis (fun t => (X t).native)
    (fun t => (X t).far) (fun t => (X t).same) envelope hPos hFace hLow hHigh hSep
    (fun t => hNest t A ((hInside t).2 _ (Or.inl rfl)) ((hInside t).2 _ (Or.inr rfl))
      (hInside t).1.1 (hInside t).1.2) hObs hLower hUpper

/-- Once the native aperture has been chosen, the far room may be
enlarged for any later outgoing separation. Both upright protected
cores are removed from the positively tiled region up to the same
literal far boundary at which the outgoing fragment is delivered. -/
theorem TwoAxisCondition.exists_positiveNativeCoreHandoff_three {P : Finset (Box 3)}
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
        (lo hi : Site 3),
      Fintype.card I ≤ 2 → aperture ≤ T → aperture ≤ pad → 0 < minSpan →
      (∀ t, mode.hasExit (axis t)) → Function.Injective axis →
      (∀ j, lo j = 0 ∨ lo j + (aperture : ℤ) ≤ 0) →
      (∀ j, aperture ≤ f j) → (∀ j, f j + aperture ≤ L j) →
      (∀ j, F.upper j - F.lower j = (f j : ℤ)) →
      (∀ j, blockedCohortMeshLabels (Finset.univ : Finset Unit) (fun _ => F) T j ⊆ banned j) →
      (∀ t j, j ≠ (2 : Fin 3) → (X t).far j ∉ banned j) →
      (∀ j ≠ (2 : Fin 3), Function.Injective fun t => (X t).far j) →
      (∀ j, (openCornerReach f L j : ℤ) + (aperture : ℤ) ≤ hi j) →
      (∀ t, aperture ≤ (X t).native.span) →
      (∀ t, (openCornerReach f L (axis t) : ℤ) + (X t).native.span + 3 * (T : ℤ) + aperture ≤ hi (axis t)) →
      (∀ t, (openCornerReach f L (openCornerTurnAxis (axis t)) : ℤ) + (aperture : ℤ) ≤ cut t) →
      (∀ t, cut t + (X t).turn + 3 * (T : ℤ) + aperture ≤ hi (openCornerTurnAxis (axis t))) →
      let R := openCornerBox (openCornerAnchor F s) s lo hi
      let boxes := nativeDeliveryChartBoxes mode F R f L s axis (fun t => (X t).native) (fun t => (X t).far)
      let levels := bentTrackChartLevels R boxes
      let U := cohortCommonExterior R Finset.univ boxes
      (∀ t, (T : ℤ) ≤ (nativeDeliveryEnd R T (X t).far (s 2)).2 - (nativeDeliveryEnd R T (X t).far (s 2)).1) →
      (∀ j x, x ∈ levels j → if s j then R.lower j < x → (room j : ℤ) ≤ x - R.lower j
        else x < R.upper j → (room j : ℤ) ≤ R.upper j - x) →
      (∀ t, if s 0 then R.lower 0 < (boxes t).lower 0 else (boxes t).upper 0 < R.upper 0) →
      ∃ Y : ExteriorReceiver P M a K gap R,
        Y.axis = 2 ∧ Y.reflected = s 2 ∧ Y.height = capDepth ∧
        FiniteRegionTiling P (U ∪ Y.output) ∧ finiteRegionCharge P Y.output = -finiteRegionCharge P U := by
  obtain ⟨D, hD, solve⟩ := hP.exists_positiveProjectedMarkedOutlet_three
  refine ⟨D, hD, fun M hM hDM scaleFloor => ?_⟩
  obtain ⟨minimum, _, solve⟩ := solve M hM hDM
  obtain ⟨a, hA, ha, hMod⟩ := exists_phaseOneScale_ge M (max minimum scaleFloor)
  obtain ⟨K, fat, clear, hFat, hClear, solve⟩ := solve a ((le_max_left _ _).trans hA) hMod ((28 * 28) ^ 3)
  let aperture := max 2 fat
  have h2 : 2 ≤ aperture := le_max_left _ _
  have hfa : fat ≤ aperture := le_max_right _ _
  have hAP : 0 < aperture := hFat.trans_le hfa
  refine ⟨a, K, aperture, clear, ha, (le_max_right _ _).trans hA, hMod, h2, hClear, ?_⟩
  intro gap capDepth hg hCap room I J _ _ banned T pad minSpan turnMargin extra mode F f L s axis cut
    X lo hi hCount hT hPad hMin hAxis hAxisInj hLo hf hL hSize hBanned hSafe hPrivate hHi hSpan
    hSpanFit hTurnLo hTurnHi R boxes levels U hDepth hRoom hBefore
  have hTpos := hAP.trans_le hT
  have hAxis' (t : I) : axis t ≠ 2 := OpenCornerExteriorMode.hasExit_ne_vertical (hAxis t)
  have hJ (j : Fin 3) : lo j ≤ 0 := by
    have h := hLo j
    have hn := Int.natCast_nonneg aperture
    omega
  have hL' (j : Fin 3) : f j ≤ L j := (Nat.le_add_right _ _).trans (hL j)
  have hTurnLow (t : I) : (openCornerReach f L (openCornerTurnAxis (axis t)) : ℤ) + aperture ≤ cut t + (X t).turn :=
    (hTurnLo t).trans (le_add_of_nonneg_right (Int.natCast_nonneg _))
  have hfat : (fat : ℤ) ≤ aperture := Int.ofNat_le.mpr hfa
  obtain ⟨hNested, hConn⟩ := fixedAperture_connectedNativeChart banned mode F f L s axis cut X lo hi aperture
    hTpos hMin hAP hPad (h2.trans hPad) hAxis hAxisInj hJ hf hL' hHi hSpan hSpanFit hTurnLow hTurnHi
  have hConn' := nativeDeliveryColumns_from_fixedAperture banned R mode F f L s axis cut X hTpos hL' hAxis'
    (fun t => by have h := hTurnLo t; have hn := Int.natCast_nonneg aperture; omega)
    hSize hBanned hSafe hPrivate hNested hDepth hConn
  have hGaps := nativeDeliveryChartLevels_gap banned T pad minSpan turnMargin extra mode F f L s axis cut X
    lo hi fat hTpos (hfa.trans hT) (hfa.trans hPad) hAxis'
    (fun j => (hLo j).imp id (fun h => by have hh : (fat : ℤ) ≤ aperture := Int.ofNat_le.mpr hfa; omega))
    (fun j => hfa.trans (hf j)) (fun j => (Nat.add_le_add_left hfa _).trans (hL j))
    (fun j => by have h := hHi j; omega)
    (fun t => hfa.trans (hSpan t))
    (fun t => by have h := hSpanFit t; omega)
    (fun t => by have h := hTurnLow t; dsimp only; omega)
    (fun t => by have h := hTurnHi t; dsimp only; omega)
  have hPos (j : Fin 3) : R.lower j < R.upper j := by
    have hl := hJ j
    have hu := hHi j
    have hp := Int.natCast_pos.mpr hAP
    have hn := Int.natCast_nonneg (openCornerReach f L j)
    rw [← sub_pos, openCornerBox_width]
    omega
  obtain ⟨C, hN, v, hv, hFace, hWidth⟩ := exists_nativeDelivery_fatChart mode F R f L s axis
    (fun t => (X t).native) (fun t => (X t).far) fat room hFat hCount hGaps hRoom hBefore hPos hConn'
  exact solve gap capDepth hg hCap R C v 2 (s 2) hN Finset.sdiff_subset hv (hFace 2)
    (by simpa only [room, if_pos rfl] using hWidth 2)
    (fun j hj => by simpa only [room, if_neg hj, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] using hWidth j)

end ContinuousRectangleTilings
