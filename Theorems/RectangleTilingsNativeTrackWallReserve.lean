import Theorems.RectangleTilingsEarlyWallCapAtlas
import Theorems.RectangleTilingsNativeLandingPlacement

/-! Read the actual early track endpoints against both literal outer walls. -/

set_option autoImplicit false
set_option maxHeartbeats 4000000

namespace ContinuousRectangleTilings

open RectilinearNetworkSkeleton

theorem EarlyWallReserve.eligibleBox_of_inwardPlacement (A R B : HalfOpenLatticeBox 3)
    (a : Site 3) (s : Fin 3 → Bool) (reserve : ℤ) (hReserve : 0 ≤ reserve)
    (hNear : ∀ j, if s j then a j = A.upper j ∨ a j < A.upper j - reserve
      else a j = A.lower j ∨ A.lower j + reserve < a j)
    (hFar : ∀ j, if s j then A.lower j + reserve < R.lower j else R.upper j < A.upper j - reserve)
    (hInside : B.IsNestedIn R)
    (hInward : ∀ j, if s j then B.upper j + reserve < a j else a j + reserve < B.lower j) :
    EligibleBox A B reserve := by
  apply eligibleBox_of_inset
  intro j
  have hn := hNear j
  have hf := hFar j
  have hi := hInside j
  have hs := hInward j
  cases he : s j <;> simp only [he, Bool.false_eq_true, if_true, if_false] at hn hf hs <;>
    rcases hn with hn | hn <;> omega

/-- Every actual early padded elbow component starts strictly inside
the near-wall reserve and stays before the already protected far wall. -/
theorem FixedApertureBentExit.trackBoxes_eligible
    {J : Type} [Fintype J] {banned : Fin 3 → Finset ℤ}
    {T pad minSpan turnMargin extra : ℕ} {F : HalfOpenLatticeBox 3} {f L : Fin 3 → ℕ}
    {s : Fin 3 → Bool} {axis : Fin 3} {cut : ℤ}
    (X : FixedApertureBentExit J banned T pad minSpan turnMargin extra F f L s axis cut)
    (A R : HalfOpenLatticeBox 3) (reserve : ℤ) (hReserve : 0 ≤ reserve)
    (hPad : reserve < (pad : ℤ)) (hF : ∀ j, reserve < (f j : ℤ)) (hL : ∀ j, f j ≤ L j)
    (hCut : reserve < cut)
    (hNear : ∀ j, let a := openCornerAnchor F s
      if s j then a j = A.upper j ∨ a j < A.upper j - reserve else a j = A.lower j ∨ A.lower j + reserve < a j)
    (hFar : ∀ j, if s j then A.lower j + reserve < R.lower j else R.upper j < A.upper j - reserve)
    (hNest : ∀ k : Fin 4, (X.native.trackBox X.far (openCornerTurnAxis axis) k).IsNestedIn R) :
    ∀ k : Fin 4, EarlyWallReserve.EligibleBox A (X.native.trackBox X.far (openCornerTurnAxis axis) k) reserve := by
  let a := openCornerAnchor F s
  let turn := openCornerTurnAxis axis
  let O := X.native.outerLink
  let N := placedGridRoom T X.native.site
  let Q := placedGridRoom T X.far
  let B := placedGridBend T X.native.site X.far turn (s turn) false
  let inward (H : HalfOpenLatticeBox 3) := ∀ j,
    if s j then H.upper j + reserve < a j else a j + reserve < H.lower j
  have hReach (j : Fin 3) : reserve < (openCornerReach f L j : ℤ) := by
    apply (hF j).trans_le
    apply Int.ofNat_le.mpr
    fin_cases j
    · exact hL 0
    · exact Nat.le_add_left _ _
    · exact hL 2
  have hOuter : inward O := by
    intro j
    by_cases hj : j = axis
    · subst j
      have hr := hReach axis
      cases hs : s axis <;>
        simp [O, a, StackedPhysicalExit.outerLink, openCornerGridExitLink, openCornerBox, hs] <;> omega
    · have hoff := Int.ofNat_le.mpr ((Nat.le_add_right _ _).trans (X.transverse j hj).1 : pad ≤ X.native.offset j)
      cases hs : s j <;>
        simp [O, a, StackedPhysicalExit.outerLink, openCornerGridExitLink, openCornerBox, hs, hj] <;> omega
  have hNative : inward N := by
    intro j
    have ho := hOuter j
    by_cases hj : j = axis
    · subst j
      have he := X.native.profile.end_face
      change (if s axis then N.upper axis = O.lower axis else O.upper axis = N.lower axis) at he
      have hw := (hNest 0 axis).2.1
      change O.lower axis ≤ O.upper axis at hw
      cases hs : s axis <;> simp only [hs, Bool.false_eq_true, if_false, if_true] at he ho ⊢ <;> omega
    · obtain ⟨hl, hu, _, _⟩ := X.native.profile.transverse j hj
      change N.lower j = O.lower j at hl
      change N.upper j = O.upper j at hu
      rwa [hl, hu]
  have hRoom : inward Q := by
    intro j
    by_cases hj : j = turn
    · subst j
      have he := X.turn_plane
      have hn := Int.natCast_nonneg X.turn
      change (if s turn then Q.upper turn = a turn - cut - X.turn
        else Q.lower turn = a turn + cut + X.turn) at he
      cases hs : s turn <;> simp only [hs, Bool.false_eq_true, if_true, if_false] at he ⊢ <;> omega
    · have hSame := X.same j hj
      simpa only [Q, N, placedGridRoom, hSame] using hNative j
  have hBend : inward B := by
    intro j
    have hN := hNative j
    have hQ := hRoom j
    by_cases hj : j = turn
    · subst j
      have hNOrder := (hNest 1 turn).2.1
      have hQOrder := (hNest 3 turn).2.1
      change N.lower turn ≤ N.upper turn at hNOrder
      change Q.lower turn ≤ Q.upper turn at hQOrder
      cases hs : s turn <;>
        simp only [hs, Bool.false_eq_true, if_false, if_true] at hN hQ ⊢ <;>
        simp only [B, placedGridBend, HalfOpenLatticeBox.axisSlab, Function.update_self, hs,
          Bool.false_eq_true, if_false, if_true] <;>
        (first | change a turn + reserve < N.upper turn | change N.lower turn + reserve < a turn) <;> omega
    · simpa [B, placedGridBend, HalfOpenLatticeBox.axisSlab, Function.update_of_ne hj, N] using hN
  intro k
  apply EarlyWallReserve.eligibleBox_of_inwardPlacement A R _ a s reserve hReserve hNear hFar (hNest k)
  fin_cases k
  · exact hOuter
  · exact hNative
  · exact hBend
  · exact hRoom

end ContinuousRectangleTilings
