import Theorems.RectangleTilingsPreparedNativePaths

/-! Literal enclosure bounds of the prepared path and delivery rooms. -/
set_option autoImplicit false
set_option maxHeartbeats 3900000
noncomputable section

namespace ContinuousRectangleTilings

open RectilinearNetworkSkeleton

theorem nativeOldBand_subset_paddedHull {I J : Type} [Fintype I] [Fintype J]
    (banned : Fin 3 → Finset ℤ) {T pad minSpan turnMargin extra : ℕ}
    (mode : OpenCornerExteriorMode) (F : HalfOpenLatticeBox 3) (f L : Fin 3 → ℕ)
    (s : Fin 3 → Bool) (axis : I → Fin 3) (cut : I → ℤ)
    (X : ∀ t, FixedApertureBentExit J banned T pad minSpan turnMargin extra F f L s (axis t) (cut t))
    (hT : 0 < T) (hTurn : 0 < turnMargin) (hAxis : ∀ t, axis t ≠ 2)
    (hL : ∀ j, f j ≤ L j) (hSpan : ∀ t, 0 < (X t).native.span)
    (hCut : ∀ t, 0 ≤ cut t)
    (hTurnFit : ∀ t, let j := openCornerTurnAxis (axis t)
      cut t + (X t).turn + 3 * (T : ℤ) ≤ (openCornerReach f L j : ℤ) + extra) :
    let a := openCornerAnchor F s
    let H := openCornerHull a s (openCornerPaddedReach f L extra)
    let old := (mode.nativeObstacle a s f L : Set (Site 3)) ∪
      {x | ∃ t, x ∈ (X t).native.bentTrackCells (X t).far (openCornerTurnAxis (axis t))}
    old ⊆ H.cells := by
  intro a H old x hx
  have hOld := nativeBentChartBoxes_nested_paddedHull banned mode F f L s axis cut X
    hT hTurn hAxis hL hSpan hCut hTurnFit
  apply (H.mem_finsetCells_iff x).mp
  rcases hx with hx | ⟨t, ht⟩
  · obtain ⟨k, _, hk⟩ := Finset.mem_biUnion.mp hx
    exact (hOld (Sum.inl k)).finsetCells_subset hk
  · rw [← (X t).native.trackBox_cover] at ht
    obtain ⟨k, _, hk⟩ := Finset.mem_biUnion.mp ht
    exact (hOld (Sum.inr (t, k))).finsetCells_subset hk

theorem nativeBeforeLanding_nested (R : HalfOpenLatticeBox 3)
    (side : Bool) (plane : ℤ) (hPos : ∀ j, R.lower j ≤ R.upper j)
    (hLo : R.lower 2 ≤ plane) (hHi : plane ≤ R.upper 2) :
    (nativeBeforeLanding R side plane).IsNestedIn R := by
  intro j
  by_cases hj : j = 2
  · subst j
    cases side <;> simp [nativeBeforeLanding, HalfOpenLatticeBox.axisSlab, hLo, hHi]
  · simp [nativeBeforeLanding, HalfOpenLatticeBox.axisSlab, Function.update_of_ne hj, hPos]

theorem nativeLandingRoom_nested (R : HalfOpenLatticeBox 3)
    (T wing : ℕ) (p : Site 3) (side : Bool) (plane : ℤ)
    (hLo : R.lower 2 ≤ plane) (hHi : plane ≤ R.upper 2)
    (hTangent : ∀ j ≠ (2 : Fin 3), R.lower j ≤ (nativeLandingRoom R T wing p side plane).lower j ∧
      (nativeLandingRoom R T wing p side plane).upper j ≤ R.upper j) :
    (nativeLandingRoom R T wing p side plane).IsNestedIn R := by
  intro j
  by_cases hj : j = 2
  · subst j
    cases side <;> simp [nativeLandingRoom, HalfOpenLatticeBox.axisSlab, hLo, hHi]
  · exact ⟨(hTangent j hj).1, sub_nonneg.mp (by
      rw [nativeLandingRoom_tangent_width _ _ _ _ _ _ j hj]
      positivity), (hTangent j hj).2⟩

theorem nativeDeliveryColumn_subset_of_nestedRoom (R : HalfOpenLatticeBox 3)
    (T : ℕ) (p : Site 3) (side : Bool)
    (hRoom : (placedGridRoom T p).IsNestedIn R) :
    (nativeDeliveryColumn R T p side).finsetCells ⊆ R.finsetCells := by
  intro x hx
  have hp := ((nativeDeliveryColumn R T p side).mem_finsetCells_iff x).mp hx
  apply (R.mem_finsetCells_iff x).mpr
  intro j
  have hr := hRoom j
  have ht := Int.natCast_nonneg T
  have hh := hp j
  by_cases hj : j = 2
  · subst j
    cases side <;> simp [nativeDeliveryColumn, nativeDeliveryEnd, HalfOpenLatticeBox.axisSlab] at hh <;> omega
  · simp only [nativeDeliveryColumn, HalfOpenLatticeBox.axisSlab, Function.update_of_ne hj, placedGridCore] at hh
    simp only [placedGridRoom] at hr
    omega

/-- The original protected arm, literal bent track, upright core, and
wide landing are all contained in the same enclosure. -/
theorem FixedApertureBentExit.nativePathCore_subset_enclosure
    {J : Type} [Fintype J] {banned : Fin 3 → Finset ℤ}
    {T pad minSpan turnMargin extra : ℕ} {F : HalfOpenLatticeBox 3} {f L : Fin 3 → ℕ}
    {s : Fin 3 → Bool} {axis : Fin 3} {cut : ℤ}
    (X : FixedApertureBentExit J banned T pad minSpan turnMargin extra F f L s axis cut)
    (R : HalfOpenLatticeBox 3) (wing : ℕ) (plane : ℤ) :
    let before := nativeBeforeLanding R (s 2) plane
    let entry := X.native.literalArmCore.finsetCells ∪ X.native.bentTrackCells X.far (openCornerTurnAxis axis)
    entry ⊆ R.finsetCells → before.IsNestedIn R → (placedGridRoom T X.far).IsNestedIn before →
    (nativeLandingRoom R T wing X.far (s 2) plane).IsNestedIn R →
    X.nativePathCore R wing plane ⊆ R.finsetCells := by
  intro before entry hEntry hBefore hRoom hLand
  exact Finset.union_subset (Finset.union_subset hEntry
    ((nativeDeliveryColumn_subset_of_nestedRoom before T X.far (s 2) hRoom).trans hBefore.finsetCells_subset))
      hLand.finsetCells_subset

end ContinuousRectangleTilings
