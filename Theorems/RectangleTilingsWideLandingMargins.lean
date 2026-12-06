import Theorems.RectangleTilingsWideLandingSafeDelivery
import Theorems.RectangleTilingsNativeFreeCornerWindow

/-! Both literal tangent margins of the widened native landing. -/
set_option autoImplicit false
set_option maxHeartbeats 3200000
noncomputable section

namespace ContinuousRectangleTilings

open RectilinearNetworkSkeleton

/-- The padded path and the late enclosure margin give actual room at
both tangent endpoints, including when the physical native direction
is reflected. This room provides the free lower/lower outlet window
and keeps the full outer lead tangent rectangle inside the enclosure. -/
theorem FixedApertureBentExit.wideLanding_tangentMargins
    {J : Type} [Fintype J] {banned : Fin 3 → Finset ℤ}
    {T pad minSpan turnMargin extra : ℕ} {F : HalfOpenLatticeBox 3} {f L : Fin 3 → ℕ}
    {s : Fin 3 → Bool} {axis : Fin 3} {cut : ℤ}
    (X : FixedApertureBentExit J banned T pad minSpan turnMargin extra F f L s axis cut)
    (lo hi : Site 3) (wing fat margin : ℕ) (plane : ℤ) (hAxis : axis ≠ 2)
    (hLo : ∀ j, lo j ≤ 0) (j : Fin 3) (hj : j ≠ 2)
    (hNear : (margin : ℤ) ≤ (openCornerReach f L j : ℤ) + fat)
    (hFar : (openCornerReach f L j : ℤ) + extra + margin ≤ hi j) :
    let r := (openCornerReach f L j : ℤ)
    let z := if j = axis then r + (X.native.span : ℤ) else cut + (X.turn : ℤ)
    let R := openCornerBox (openCornerAnchor F s) s lo hi
    let land := nativeLandingRoom R T wing X.far (s 2) plane
    r + (fat : ℤ) + wing ≤ z + (T : ℤ) → z + 2 * (T : ℤ) + wing + fat ≤ r + extra →
    R.lower j + (margin : ℤ) ≤ land.lower j ∧ land.upper j + (margin : ℤ) ≤ R.upper j := by
  intro r z R land hStart hEnd
  have hRoom := X.farRoom_outward_near hAxis j hj
  have hl := hLo j
  have hf := Int.natCast_nonneg fat
  cases hs : s j <;>
    simp [R, land, openCornerBox, nativeLandingRoom, HalfOpenLatticeBox.axisSlab, placedGridCore,
      placedGridRoom, Function.update_of_ne hj, hs] at hRoom ⊢ <;> omega

/-- The actual coarse outer lead needs one additional coarse width
on either side of the known centered core window. -/
theorem nativeWideGridOuterRoom_tangentFit (R : HalfOpenLatticeBox 3) (T enlargement : ℕ)
    (fine coarse : Site 3) (side : Bool) (plane : ℤ)
    (hLabel : ∀ j ≠ (2 : Fin 3), fine j = wideNativeFineLabel enlargement (coarse j))
    (hMargin : ∀ j ≠ (2 : Fin 3), let scale := wideNativeGridScale T enlargement
      let land := nativeLandingRoom R T (wideNativeGridWing T enlargement) fine side plane
      R.lower j + (scale : ℤ) ≤ land.lower j ∧ land.upper j + (scale : ℤ) ≤ R.upper j) :
    ∀ j ≠ (2 : Fin 3), let scale := wideNativeGridScale T enlargement
      R.lower j ≤ (placedGridRoom scale coarse).lower j ∧ (placedGridRoom scale coarse).upper j ≤ R.upper j := by
  intro j hj scale
  have ⟨hL, hU⟩ := nativeLandingRoom_wideGrid_tangent R T enlargement fine coarse side plane j hj (hLabel j hj)
  have hm := hMargin j hj
  dsimp only at hm
  rw [hL, hU] at hm
  dsimp only [scale]
  simp only [placedGridRoom, placedGridCore] at hm ⊢
  exact ⟨by omega, by omega⟩

end ContinuousRectangleTilings
