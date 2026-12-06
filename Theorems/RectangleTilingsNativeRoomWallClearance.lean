import Theorems.RectangleTilingsWideLandingChartWindows

/-! Strict enclosure margins of the two literal native track rooms. -/
set_option autoImplicit false
set_option maxHeartbeats 2300000
noncomputable section

namespace ContinuousRectangleTilings

open RectilinearNetworkSkeleton

private theorem placedRoom_strict_of_orientedEndpoints
    (a : Site 3) (s : Fin 3 → Bool) (lo hi : Site 3) (T : ℕ) (p : Site 3) (j : Fin 3) (x : ℤ)
    (hLo : lo j + 1 ≤ x) (hHi : x + 3 * (T : ℤ) + 1 ≤ hi j)
    (hFace : if s j then (placedGridRoom T p).upper j = a j - x
      else (placedGridRoom T p).lower j = a j + x) :
    let R := openCornerBox a s lo hi
    R.lower j + 1 ≤ (placedGridRoom T p).lower j ∧
      (placedGridRoom T p).upper j + 1 ≤ R.upper j := by
  have hw : (placedGridRoom T p).upper j - (placedGridRoom T p).lower j = 3 * (T : ℤ) := by
    simp [placedGridRoom]
  intro R
  cases hs : s j <;> simp [R, openCornerBox, hs] at hFace ⊢ <;> omega

/-- Both the native turn and its widened landing seed room lie strictly
between the actual enclosure walls, including along a retained near wall. -/
theorem FixedApertureBentExit.strict_seedRoomMargins
    {J : Type} [Fintype J] {banned : Fin 3 → Finset ℤ}
    {T pad minSpan turnMargin extra : ℕ} {F : HalfOpenLatticeBox 3} {f L : Fin 3 → ℕ}
    {s : Fin 3 → Bool} {axis : Fin 3} {cut : ℤ}
    (X : FixedApertureBentExit J banned T pad minSpan turnMargin extra F f L s axis cut)
    (lo hi : Site 3) (hPad : 0 < pad) (hSpan : 0 < X.native.span)
    (hLo : ∀ j, lo j ≤ 0)
    (hF : ∀ j, (f j : ℤ) ≤ hi j)
    (hSpanFit : (openCornerReach f L axis : ℤ) + X.native.span + 3 * (T : ℤ) + 1 ≤ hi axis)
    (hCut : 0 ≤ cut)
    (hTurn : 0 < X.turn)
    (hTurnFit : cut + X.turn + 3 * (T : ℤ) + 1 ≤ hi (openCornerTurnAxis axis)) :
    let R := openCornerBox (openCornerAnchor F s) s lo hi
    (∀ j, R.lower j + 1 ≤ (placedGridRoom T X.native.site).lower j ∧
      (placedGridRoom T X.native.site).upper j + 1 ≤ R.upper j) ∧
    (∀ j, R.lower j + 1 ≤ (placedGridRoom T X.far).lower j ∧
      (placedGridRoom T X.far).upper j + 1 ≤ R.upper j) := by
  intro R
  let a := openCornerAnchor F s
  have hNative (j : Fin 3) : R.lower j + 1 ≤ (placedGridRoom T X.native.site).lower j ∧
      (placedGridRoom T X.native.site).upper j + 1 ≤ R.upper j := by
    by_cases hj : j = axis
    · subst j
      have hFace := X.native.profile.end_face
      refine placedRoom_strict_of_orientedEndpoints a s lo hi T X.native.site axis
        ((openCornerReach f L axis : ℤ) + X.native.span) ?_ hSpanFit ?_
      · have hp := Int.natCast_pos.mpr hSpan
        have hn := Int.natCast_nonneg (openCornerReach f L axis)
        have hl := hLo axis
        omega
      · cases hs : s axis <;> simp [a, openCornerGridExitLink, openCornerBox, hs, sub_add_eq_sub_sub] at hFace ⊢
        · exact hFace.symm
        · exact hFace
    · have hFace := X.native.profile.transverse j hj
      have hlo := (X.transverse j hj).1
      have hhi := (X.transverse j hj).2.2
      have hf := hF j
      have hl := hLo j
      have hUsed : 0 < X.native.offset j := by
        simp only [openCornerNativeOffset] at hlo
        omega
      apply placedRoom_strict_of_orientedEndpoints a s lo hi T X.native.site j (X.native.offset j)
      · have h := Int.natCast_pos.mpr hUsed
        omega
      · have h : (X.native.offset j : ℤ) + 3 * (T : ℤ) + pad ≤ f j := by exact_mod_cast hhi
        omega
      · cases hs : s j
        · simpa [a, openCornerGridExitLink, openCornerBox, hs, hj] using hFace.1
        · simpa [a, openCornerGridExitLink, openCornerBox, hs, hj] using hFace.2.1
  refine ⟨hNative, fun j => ?_⟩
  by_cases hj : j = openCornerTurnAxis axis
  · subst j
    refine placedRoom_strict_of_orientedEndpoints a s lo hi T X.far _ (cut + X.turn) ?_ hTurnFit ?_
    · have hl := hLo (openCornerTurnAxis axis)
      have ht := Int.natCast_pos.mpr hTurn
      omega
    · simpa [a, sub_add_eq_sub_sub, add_assoc] using X.turn_plane
  · simpa only [placedGridRoom, X.same j hj] using hNative j

end ContinuousRectangleTilings
