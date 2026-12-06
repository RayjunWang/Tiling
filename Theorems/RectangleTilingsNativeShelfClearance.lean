import Theorems.RectangleTilingsRegularCombShelves
import Theorems.RectangleTilingsActualPaddedWideGuards
import Theorems.RectangleTilingsWideNativeLeadReceiver

/-! Retain the common high shelves beside even a literal wall contact. -/
set_option autoImplicit false
set_option maxHeartbeats 3200000
noncomputable section

namespace ContinuousRectangleTilings

open RectilinearNetworkSkeleton

/-- A long inward retreat pays for the reserved regular shelves even
when the physical source touches an outer wall. Away from wall contacts,
the known enlargement bound pays for both margins. -/
theorem nativeInwardRoom_margins_of_raw_wall_contact
    {d : ℕ} (B F G R : HalfOpenLatticeBox d) (j : Fin d) (side : Bool)
    (radius left right : ℤ) (hLeft : 0 < left) (hRight : 0 < right)
    (hF : F.lower j ≤ F.upper j)
    (hR : R.IsNestedIn G) (hG : G.IsNestedIn B) (hPos : R.lower j < R.upper j)
    (hGrowL : F.lower j - G.lower j ≤ radius) (hGrowR : G.upper j - F.upper j ≤ radius)
    (hRawL : F.lower j = B.lower j ∨ radius + left ≤ F.lower j - B.lower j)
    (hRawR : F.upper j = B.upper j ∨ radius + right ≤ B.upper j - F.upper j)
    (hDirection : if side then R.upper j + right ≤ F.lower j else F.upper j + left ≤ R.lower j) :
    B.lower j + left ≤ R.lower j ∧ R.upper j + right ≤ B.upper j := by
  have hG' := hG j
  have hR' := hR j
  constructor
  · rcases hRawL with h | h
    · cases side <;> simp only [Bool.false_eq_true, if_false, if_true] at hDirection <;> omega
    · omega
  · rcases hRawR with h | h
    · cases side <;> simp only [Bool.false_eq_true, if_false, if_true] at hDirection <;> omega
    · omega

/-- The chosen regular mouth of a wide native lead is beyond its true
original footprint in each coordinate. The two tangent retreats pay for
the outer coarse-room collar, rather than only bounding its core. -/
theorem FixedApertureBentExit.nativeWideLeadRoom_retreat
    {J : Type} [Fintype J] {banned : Fin 3 → Finset ℤ}
    {T pad minSpan turnMargin extra : ℕ} {F : HalfOpenLatticeBox 3} {f L : Fin 3 → ℕ}
    {s : Fin 3 → Bool} {axis : Fin 3} {cut : ℤ}
    (X : FixedApertureBentExit J banned T pad minSpan turnMargin extra F f L s axis cut)
    (R : HalfOpenLatticeBox 3) (coarse : Site 3) (enlargement fat : ℕ) (plane : ℤ)
    (left right : Fin 3 → ℤ) (hAxis : axis ≠ 2)
    (hSize : ∀ j, F.upper j - F.lower j = (f j : ℤ))
    (hFine : ∀ j ≠ (2 : Fin 3), X.far j = wideNativeFineLabel enlargement (coarse j)) :
    let a := openCornerAnchor F s
    let wing := wideNativeGridWing T enlargement
    let mesh := wideNativeGridScale T enlargement
    let D := placedGridRoom mesh coarse
    (∀ j ≠ (2 : Fin 3), let r := (openCornerReach f L j : ℤ)
      let z := if j = axis then r + ((X.native.span : ℕ) : ℤ) else cut + ((X.turn : ℕ) : ℤ)
      r + (fat : ℤ) + wing ≤ z + (T : ℤ) ∧
      (f j : ℤ) + (if s j then right j else left j) + mesh ≤ r + fat) →
    (f 2 : ℤ) + (if s 2 then right 2 else left 2) ≤ openCornerAmbientHi a s R 2 →
    0 ≤ (nativeWideLeadEnds R mesh coarse (s 2)).2 - (nativeWideLeadEnds R mesh coarse (s 2)).1 →
    ∀ j, if s j then D.upper j + right j ≤ F.lower j else F.upper j + left j ≤ D.lower j := by
  intro a wing mesh D hLocal hVertical hLength j
  have hf := hSize j
  by_cases hj : j = 2
  · subst j
    cases hs : s 2 <;>
      simp [D, openCornerAmbientHi, nativeWideLeadEnds, openCornerAnchor, a, hs] at hVertical hLength ⊢ <;> omega
  let A := nativeLandingRoom R T wing X.far (s 2) plane
  have hTangent := nativeLandingRoom_wideGrid_tangent R T enlargement X.far coarse (s 2) plane j hj (hFine j hj)
  change A.lower j = (placedGridCore mesh coarse).lower j ∧ A.upper j = (placedGridCore mesh coarse).upper j at hTangent
  have hlo : A.lower j = D.lower j + (mesh : ℤ) := by
    change A.lower j = (placedGridRoom mesh coarse).lower j + (mesh : ℤ)
    rw [hTangent.1]
    simp only [placedGridRoom, placedGridCore]
  have hhi : A.upper j + (mesh : ℤ) = D.upper j := by
    change A.upper j + (mesh : ℤ) = (placedGridRoom mesh coarse).upper j
    rw [hTangent.2]
    simp only [placedGridRoom, placedGridCore]
    omega
  let z := if j = axis then (openCornerReach f L j : ℤ) + X.native.span else cut + X.turn
  have hOut := X.farRoom_outward_near hAxis j hj
  change (if s j then (placedGridRoom T X.far).upper j = a j - z
    else (placedGridRoom T X.far).lower j = a j + z) at hOut
  have hIn := hLocal j hj
  change (openCornerReach f L j : ℤ) + fat + wing ≤ z + T ∧
    (f j : ℤ) + (if s j then right j else left j) + mesh ≤ (openCornerReach f L j : ℤ) + fat at hIn
  cases hs : s j <;>
    simp [A, nativeLandingRoom, HalfOpenLatticeBox.axisSlab, Function.update_of_ne hj, placedGridRoom,
      placedGridCore, openCornerAnchor, a, hs] at hOut hIn hlo hhi ⊢ <;> omega

end ContinuousRectangleTilings
