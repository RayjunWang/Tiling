import Theorems.RectangleTilingsNativeDeliveryPositive

/-! An explicit widening budget for the marked native delivery room. -/

set_option autoImplicit false
set_option maxHeartbeats 3300000
noncomputable section

namespace ContinuousRectangleTilings

open RectilinearNetworkSkeleton

private theorem straightTrackBox_pos {J : Type*} [Fintype J] {banned : Fin 3 → Finset ℤ}
    {T pad minSpan turnMargin extra : ℕ} {F : HalfOpenLatticeBox 3} {f L : Fin 3 → ℕ}
    {s : Fin 3 → Bool} {axis : Fin 3} {cut : ℤ}
    (X : FixedApertureBentExit J banned T pad minSpan turnMargin extra F f L s axis cut)
    (hT : 0 < T) (hSpan : 0 < X.native.span) (hTurn : 0 < turnMargin) (k : Fin 4) (j : Fin 3) :
    let B := X.native.trackBox X.far (openCornerTurnAxis axis) k
    B.lower j < B.upper j := by
  have hT' : (0 : ℤ) < (T : ℤ) := Int.natCast_pos.mpr hT
  fin_cases k
  · change X.native.outerLink.lower j < X.native.outerLink.upper j
    rw [← sub_pos]
    have hSpan' : (0 : ℤ) < (X.native.span : ℤ) := Int.natCast_pos.mpr hSpan
    by_cases hj : j = axis <;>
      simp [StackedPhysicalExit.outerLink, openCornerGridExitLink, openCornerBox_width, hj] <;> omega
  · change (placedGridRoom T X.native.site).lower j < (placedGridRoom T X.native.site).upper j
    simp [placedGridRoom]
    omega
  · let B := placedGridBend T X.native.site X.far (openCornerTurnAxis axis) (s (openCornerTurnAxis axis)) false
    change B.lower j < B.upper j
    by_cases hj : j = openCornerTurnAxis axis
    · rw [hj]
      have h := X.turn_width
      have h' : (0 : ℤ) < (turnMargin : ℤ) := Int.natCast_pos.mpr hTurn
      change (turnMargin : ℤ) ≤ B.upper _ - B.lower _ at h
      omega
    · simp [B, placedGridBend, HalfOpenLatticeBox.axisSlab, Function.update_of_ne hj, placedGridRoom]
      omega
  · change (placedGridRoom T X.far).lower j < (placedGridRoom T X.far).upper j
    simp [placedGridRoom]
    omega

private theorem nativeObstacleBox_nested_hull (mode : OpenCornerExteriorMode)
    (a : Site 3) (s : Fin 3 → Bool) (f L : Fin 3 → ℕ)
    (hL : ∀ j, f j ≤ L j) (extra : ℕ) (k : Fin 3) :
    (mode.obstacleBoxes a s f L k).IsNestedIn (openCornerHull a s (openCornerPaddedReach f L extra)) := by
  intro j
  have h0 : (f 0 : ℤ) ≤ L 0 := Int.ofNat_le.mpr (hL 0)
  have h1 : (f 1 : ℤ) ≤ L 1 := Int.ofNat_le.mpr (hL 1)
  have h2 : (f 2 : ℤ) ≤ L 2 := Int.ofNat_le.mpr (hL 2)
  have hE : (0 : ℤ) ≤ extra := Int.natCast_nonneg _
  cases mode <;> fin_cases k <;> fin_cases j <;>
    simp [OpenCornerExteriorMode.obstacleBoxes, openCornerRect, openCornerArenas,
      openCornerHull, openCornerPaddedReach, openCornerReach, openCornerBox] <;>
    split <;> omega

/-- Each actual native obstacle or horizontal track piece lies inside
the padded native hull, including the empty placeholders. -/
theorem nativeBentChartBoxes_nested_paddedHull {I J : Type} [Fintype J]
    (banned : Fin 3 → Finset ℤ) {T pad minSpan turnMargin extra : ℕ}
    (mode : OpenCornerExteriorMode) (F : HalfOpenLatticeBox 3) (f L : Fin 3 → ℕ)
    (s : Fin 3 → Bool) (axis : I → Fin 3) (cut : I → ℤ)
    (X : ∀ t, FixedApertureBentExit J banned T pad minSpan turnMargin extra F f L s (axis t) (cut t))
    (hT : 0 < T) (hTurnMargin : 0 < turnMargin)
    (hAxis : ∀ t, axis t ≠ 2) (hL : ∀ j, f j ≤ L j)
    (hSpan : ∀ t, 0 < (X t).native.span) (hCut : ∀ t, 0 ≤ cut t)
    (hTurnFit : ∀ t, let j := openCornerTurnAxis (axis t)
      cut t + (X t).turn + 3 * (T : ℤ) ≤ (openCornerReach f L j : ℤ) + extra)
    (b : Fin 3 ⊕ (I × Fin 4)) :
    (nativeBentChartBoxes mode F f L s axis (fun t => (X t).native) (fun t => (X t).far) b).IsNestedIn
      (openCornerHull (openCornerAnchor F s) s (openCornerPaddedReach f L extra)) := by
  let a := openCornerAnchor F s
  let H := openCornerHull a s (openCornerPaddedReach f L extra)
  have hF (j : Fin 3) : f j ≤ openCornerReach f L j := by
    have h := hL j
    fin_cases j <;> simp [openCornerReach] at h ⊢
    all_goals omega
  have hOld (b : Fin 3 ⊕ (I × Fin 4)) :
      (nativeBentChartBoxes mode F f L s axis (fun t => (X t).native) (fun t => (X t).far) b).IsNestedIn H := by
    cases b with
    | inl k => exact nativeObstacleBox_nested_hull mode a s f L hL extra k
    | inr b =>
      let Z := (X b.1).native.trackBox (X b.1).far (openCornerTurnAxis (axis b.1)) b.2
      have hp := straightTrackBox_pos (X b.1) hT (hSpan b.1) hTurnMargin b.2
      have ht := (X b.1).track_subset_guard hT (hAxis b.1) hF (hCut b.1) (hTurnFit b.1)
      have hs : Z.finsetCells ⊆ H.finsetCells := by
        intro x hx
        apply ht
        rw [← (X b.1).native.trackBox_cover (X b.1).far (openCornerTurnAxis (axis b.1))]
        exact Finset.mem_biUnion.mpr ⟨b.2, Finset.mem_univ _, hx⟩
      exact fun j => ⟨(HalfOpenLatticeBox.endpoint_bounds_of_finset_subset hp hs j).1, (hp j).le,
        (HalfOpenLatticeBox.endpoint_bounds_of_finset_subset hp hs j).2⟩
  exact hOld b

/-- Widening past the bounded native hull creates the wide corner cell
and leaves the two upright deliveries as the only cuts reaching that
far plane. The argument keeps all physical endpoint phases literal. -/
theorem nativeDeliveryRoom_from_paddedReach {I J : Type} [Fintype I] [Fintype J]
    (banned : Fin 3 → Finset ℤ) {T pad minSpan turnMargin extra : ℕ}
    (mode : OpenCornerExteriorMode) (F : HalfOpenLatticeBox 3) (f L : Fin 3 → ℕ)
    (s : Fin 3 → Bool) (axis : I → Fin 3) (cut : I → ℤ)
    (X : ∀ t, FixedApertureBentExit J banned T pad minSpan turnMargin extra F f L s (axis t) (cut t))
    (lo hi : Site 3) (room : Fin 3 → ℕ) (hT : 0 < T) (hTurnMargin : 0 < turnMargin)
    (hAxis : ∀ t, axis t ≠ 2) (hL : ∀ j, f j ≤ L j)
    (hSpan : ∀ t, 0 < (X t).native.span) (hCut : ∀ t, 0 ≤ cut t)
    (hTurnFit : ∀ t, let j := openCornerTurnAxis (axis t)
      cut t + (X t).turn + 3 * (T : ℤ) ≤ (openCornerReach f L j : ℤ) + extra)
    (hLo : ∀ j, lo j ≤ 0)
    (hHi : ∀ j, (openCornerPaddedReach f L extra j : ℤ) + (room j : ℤ) + (T : ℤ) ≤ hi j) :
    let A := openCornerBox (openCornerAnchor F s) s lo hi
    let boxes := nativeDeliveryChartBoxes mode F A f L s axis (fun t => (X t).native) (fun t => (X t).far)
    let levels := bentTrackChartLevels A boxes
    (∀ t, (T : ℤ) ≤ (nativeDeliveryEnd A T (X t).far (s 2)).2 - (nativeDeliveryEnd A T (X t).far (s 2)).1) ∧
    (∀ j x, x ∈ levels j → if s j then A.lower j < x → (room j : ℤ) ≤ x - A.lower j
        else x < A.upper j → (room j : ℤ) ≤ A.upper j - x) ∧
    (∀ t, if s 0 then A.lower 0 < (boxes t).lower 0 else (boxes t).upper 0 < A.upper 0) := by
  intro A boxes levels
  let a := openCornerAnchor F s
  let H := openCornerHull a s (openCornerPaddedReach f L extra)
  let R (t : I) := placedGridRoom T (X t).far
  have hOld := nativeBentChartBoxes_nested_paddedHull banned mode F f L s axis cut X hT hTurnMargin
    hAxis hL hSpan hCut hTurnFit
  have hFar (t : I) : (R t).IsNestedIn H := hOld (Sum.inr (t, 3))
  have hBefore (j : Fin 3) :
      if s j then A.lower j + (room j : ℤ) + (T : ℤ) ≤ H.lower j
      else H.upper j + (room j : ℤ) + (T : ℤ) ≤ A.upper j := by
    have h := hHi j
    cases hs : s j <;> simp [A, H, a, openCornerHull, openCornerBox, hs] <;> omega
  have hDepth (t : I) : (T : ℤ) ≤ (nativeDeliveryEnd A T (X t).far (s 2)).2 -
      (nativeDeliveryEnd A T (X t).far (s 2)).1 := by
    have hN := hFar t 2
    have hB := hBefore 2
    have hn : (0 : ℤ) ≤ room 2 := Int.natCast_nonneg _
    cases hs : s 2 <;> simp [nativeDeliveryEnd, hs, R] at hB hN ⊢ <;> omega
  have hEx (b : (Fin 3 ⊕ (I × Fin 4)) ⊕ I) (j : Fin 3) (x : ℤ)
      (hx : x = (boxes b).lower j ∨ x = (boxes b).upper j) :
      (j = 2 ∧ x = (if s j then A.lower j else A.upper j)) ∨ H.lower j ≤ x ∧ x ≤ H.upper j := by
    cases b with
    | inl b =>
      have hb := hOld b j
      change H.lower j ≤ (boxes (Sum.inl b)).lower j ∧
        (boxes (Sum.inl b)).lower j ≤ (boxes (Sum.inl b)).upper j ∧ (boxes (Sum.inl b)).upper j ≤ H.upper j at hb
      right
      rcases hx with h | h <;> omega
    | inr t =>
      have hb := hFar t j
      by_cases hj : j = 2
      · subst j
        simp only [R] at hb
        simp only [boxes, nativeDeliveryChartBoxes, Sum.elim_inr, nativeDeliveryColumn,
          HalfOpenLatticeBox.axisSlab, Function.update_self] at hx
        cases hs : s 2
        · simp only [hs, nativeDeliveryEnd, Bool.false_eq_true, if_false] at hx ⊢
          rcases hx with h | h
          · exact Or.inr ⟨by omega, by omega⟩
          · exact Or.inl ⟨True.intro, h⟩
        · simp only [hs, nativeDeliveryEnd, if_true] at hx ⊢
          rcases hx with h | h
          · exact Or.inl ⟨True.intro, h⟩
          · exact Or.inr ⟨by omega, by omega⟩
      · simp only [boxes, nativeDeliveryChartBoxes, Sum.elim_inr, nativeDeliveryColumn,
          HalfOpenLatticeBox.axisSlab, Function.update_of_ne hj] at hx
        have hT₀ : (0 : ℤ) ≤ T := Int.natCast_nonneg _
        simp only [R, placedGridRoom] at hb
        simp only [placedGridCore] at hx
        right
        rcases hx with h | h <;> omega
  refine ⟨hDepth, ?_, ?_⟩
  · intro j x hx
    have hB := hBefore j
    have hH := hHi j
    have hL' := hLo j
    have hp : (0 : ℤ) ≤ openCornerPaddedReach f L extra j := Int.natCast_nonneg _
    have hn : (0 : ℤ) ≤ T := Int.natCast_nonneg _
    simp only [levels, bentTrackChartLevels, Finset.mem_insert, Finset.mem_biUnion, Finset.mem_univ, true_and,
      Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | ⟨b, hb⟩
    · cases hs : s j
      · simp [A, openCornerBox, hs]
        omega
      · simp
    · cases hs : s j
      · simp
      · simp [A, openCornerBox, hs]
        omega
    · have hx := hEx b j x hb
      cases hs : s j <;> simp [hs] at hB hx ⊢ <;> omega
  · intro b
    have hB := hBefore 0
    have hn : (0 : ℤ) ≤ room 0 := Int.natCast_nonneg _
    have ht : (0 : ℤ) < T := Int.natCast_pos.mpr hT
    have hl := (hEx b 0 ((boxes b).lower 0) (Or.inl rfl)).resolve_left
      (fun h => (by decide : (0 : Fin 3) ≠ 2) h.1)
    have hu := (hEx b 0 ((boxes b).upper 0) (Or.inr rfl)).resolve_left
      (fun h => (by decide : (0 : Fin 3) ≠ 2) h.1)
    cases hs : s 0 <;> simp [hs] at hB ⊢ <;> omega

end ContinuousRectangleTilings
