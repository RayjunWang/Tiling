import Theorems.RectangleTilingsPositiveNativeLanding
import Theorems.RectangleTilingsNativeDeliveryRoom
import Theorems.RectangleTilingsSparseNativeExits

/-! Literal width and phase budgets for widened native delivery rooms. -/

set_option autoImplicit false
set_option maxHeartbeats 2700000
noncomputable section

namespace ContinuousRectangleTilings

open RectilinearNetworkSkeleton

theorem exists_nativeMeshCut_inward (a : Site 3) (s : Fin 3 → Bool) (j : Fin 3)
    (T : ℕ) (hT : 0 < T) (lower : ℤ) :
    ∃ z : ℤ, lower ≤ z ∧ z < lower + (T : ℤ) ∧ (T : ℤ) ∣ physicalChartCut a s j z := by
  let phase := if s j then a j else -a j
  obtain ⟨hD, hl, hu⟩ := roundUpMultiple_spec hT (lower - phase)
  let z := roundUpMultiple T (lower - phase) + phase
  refine ⟨z, ?_, ?_, ?_⟩
  · dsimp only [z]
    omega
  · dsimp only [z]
    omega
  · cases hs : s j
    · simpa [z, phase, physicalChartCut, hs] using hD
    · have he : physicalChartCut a s j z = -roundUpMultiple T (lower - phase) := by
        simp [z, phase, physicalChartCut, hs]
      rw [he]
      exact Int.dvd_neg.mpr hD

/-- In either horizontal coordinate, the far room stands at the
original exit span or at that exit's actual turn endpoint. -/
theorem FixedApertureBentExit.farRoom_outward_near
    {J : Type*} [Fintype J] {banned : Fin 3 → Finset ℤ}
    {T pad minSpan turnMargin extra : ℕ} {F : HalfOpenLatticeBox 3} {f L : Fin 3 → ℕ}
    {s : Fin 3 → Bool} {axis : Fin 3} {cut : ℤ}
    (X : FixedApertureBentExit J banned T pad minSpan turnMargin extra F f L s axis cut)
    (hAxis : axis ≠ 2) (j : Fin 3) (hj : j ≠ 2) :
    let a := openCornerAnchor F s
    let R := placedGridRoom T X.far
    let z := if j = axis then (openCornerReach f L j : ℤ) + X.native.span else cut + X.turn
    if s j then R.upper j = a j - z else R.lower j = a j + z := by
  intro a R z
  rcases horizontal_eq_normal_or_turn hAxis hj with h | h
  · subst j
    have hp := X.native.profile.end_face
    have hs' := X.same axis (openCornerTurnAxis_ne axis).symm
    cases hs : s axis <;>
      simp [R, z, a, placedGridRoom, hs', openCornerGridExitLink, openCornerBox, hs] at hp ⊢ <;> omega
  · subst j
    have hp := X.turn_plane
    have hn := openCornerTurnAxis_ne axis
    cases hs : s (openCornerTurnAxis axis) <;>
      simp [R, z, a, hn, hs] at hp ⊢ <;> omega

/-- A late span and turn budget gives actual outward windows for both
cuts of each broad room. Widening does not change the native aperture. -/
theorem FixedApertureBentExit.landingWindow_of_outward_budget
    {J : Type*} [Fintype J] {banned : Fin 3 → Finset ℤ}
    {T pad minSpan turnMargin extra : ℕ} {F : HalfOpenLatticeBox 3} {f L : Fin 3 → ℕ}
    {s : Fin 3 → Bool} {axis : Fin 3} {cut : ℤ}
    (X : FixedApertureBentExit J banned T pad minSpan turnMargin extra F f L s axis cut)
    (hAxis : axis ≠ 2) (A : HalfOpenLatticeBox 3) (hi : Site 3) (wing fat : ℕ) (plane : ℤ)
    (j : Fin 3) (hj : j ≠ 2) :
    let a := openCornerAnchor F s
    let z := if j = axis then (openCornerReach f L j : ℤ) + X.native.span else cut + X.turn
    let B := nativeLandingRoom A T wing X.far (s 2) plane
    let orient (x : ℤ) := if s j then a j - x else x - a j
    (openCornerReach f L j : ℤ) + (fat : ℤ) + (wing : ℤ) ≤ z + (T : ℤ) →
    z + 2 * (T : ℤ) + (wing : ℤ) + (fat : ℤ) ≤ hi j →
    nativeMeshWindow hi f L fat j (orient (B.lower j)) ∧
      nativeMeshWindow hi f L fat j (orient (B.upper j)) := by
  intro a z B orient hNear hFar
  have hp := X.farRoom_outward_near hAxis j hj
  change (if s j then (placedGridRoom T X.far).upper j = a j - z
    else (placedGridRoom T X.far).lower j = a j + z) at hp
  have hT : (0 : ℤ) ≤ T := Int.natCast_nonneg _
  have hWing : (0 : ℤ) ≤ wing := Int.natCast_nonneg _
  refine ⟨Or.inr ?_, Or.inr ?_⟩
  all_goals
    cases hs : s j <;>
      simp [B, orient, nativeLandingRoom, HalfOpenLatticeBox.axisSlab, Function.update_of_ne hj,
        placedGridRoom, placedGridCore, hs] at hp ⊢ <;> omega

/-- The old node and horizontal tracks lie strictly before the
rounded delivery cut, leaving a literal unit collar for removing the
new broad rooms. -/
theorem nativeLanding_old_band_of_paddedReach {I J : Type} [Fintype I] [Fintype J]
    (banned : Fin 3 → Finset ℤ) {T pad minSpan turnMargin extra : ℕ}
    (mode : OpenCornerExteriorMode) (F : HalfOpenLatticeBox 3) (f L : Fin 3 → ℕ)
    (s : Fin 3 → Bool) (axis : I → Fin 3) (cut : I → ℤ)
    (X : ∀ t, FixedApertureBentExit J banned T pad minSpan turnMargin extra F f L s (axis t) (cut t))
    (hT : 0 < T) (hTurnMargin : 0 < turnMargin)
    (hAxis : ∀ t, axis t ≠ 2) (hL : ∀ j, f j ≤ L j) (hSpan : ∀ t, 0 < (X t).native.span)
    (hCut : ∀ t, 0 ≤ cut t)
    (hTurnFit : ∀ t, let j := openCornerTurnAxis (axis t)
      cut t + (X t).turn + 3 * (T : ℤ) ≤ (openCornerReach f L j : ℤ) + extra)
    (z : ℤ) (hz : (openCornerPaddedReach f L extra 2 : ℤ) + 1 ≤ z) :
    let a := openCornerAnchor F s
    let p := physicalChartCut a s 2 z
    let N := (mode.nativeObstacle a s f L : Set (Site 3)) ∪
      {x | ∃ t, x ∈ (X t).native.bentTrackCells (X t).far (openCornerTurnAxis (axis t))}
    ∀ x ∈ N, if s 2 then p + 1 ≤ x 2 else x 2 + 1 < p := by
  intro a p N x hx
  let H := openCornerHull a s (openCornerPaddedReach f L extra)
  have hOld := nativeBentChartBoxes_nested_paddedHull banned mode F f L s axis cut X hT hTurnMargin
    hAxis hL hSpan hCut hTurnFit
  have hh : x ∈ H.finsetCells := by
    rcases hx with hn | ⟨t, ht⟩
    · obtain ⟨k, _, hk⟩ := Finset.mem_biUnion.mp hn
      exact (hOld (Sum.inl k)).finsetCells_subset hk
    · rw [← (X t).native.trackBox_cover] at ht
      obtain ⟨k, _, hk⟩ := Finset.mem_biUnion.mp ht
      exact (hOld (Sum.inr (t, k))).finsetCells_subset hk
  have h := (H.mem_finsetCells_iff x).mp hh 2
  cases hs : s 2 <;> simp [H, p, openCornerHull, openCornerBox, physicalChartCut, hs] at h ⊢ <;> omega

end ContinuousRectangleTilings
