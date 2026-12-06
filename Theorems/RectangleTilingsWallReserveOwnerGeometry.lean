import Theorems.RectangleTilingsWallEligibleNativeBranch
import Theorems.RectangleTilingsNativeOwnerReceiverAtlas

/-! Map the actual selected native guards and receiver hull to the reserve requirements. -/
set_option autoImplicit false
set_option maxHeartbeats 3600000
noncomputable section

namespace ContinuousRectangleTilings

open EarlyWallReserve RectilinearNetworkSkeleton

theorem openCornerAnchor.reserveNear_of_wallMargins (A F : HalfOpenLatticeBox 3)
    (s : Fin 3 → Bool) (reserve gap : ℤ) (hGap : reserve < gap)
    (hF : ∀ j, (F.lower j = A.lower j ∨ gap ≤ F.lower j - A.lower j) ∧
      (F.upper j = A.upper j ∨ gap ≤ A.upper j - F.upper j)) :
    ∀ j, let a := openCornerAnchor F s
      if s j then a j = A.upper j ∨ a j < A.upper j - reserve
      else a j = A.lower j ∨ A.lower j + reserve < a j := by
  intro j a
  have h := hF j
  cases hs : s j <;> simp only [a, openCornerAnchor, hs, Bool.false_eq_true, if_false, if_true]
  · exact h.1.imp id (by intro he; omega)
  · exact h.2.imp id (by intro he; omega)

theorem NativeOwnerReceiver.reserveFar_of_guardMargins
    {Q : Finset (Box 3)} {M a K gap height T mesh outerDepth : ℕ}
    {anchor : Site 3} {side : Fin 3 → Bool} {guard : HalfOpenLatticeBox 3}
    (N : NativeOwnerReceiver Q M a K gap height T mesh outerDepth anchor side guard)
    (A : HalfOpenLatticeBox 3) (reserve clearance : ℤ) (hClear : reserve < clearance)
    (hGuard : ∀ j, if side j then A.lower j + clearance ≤ guard.lower j
      else guard.upper j + clearance ≤ A.upper j) :
    ∀ j, if side j then A.lower j + reserve < N.box.lower j else N.box.upper j < A.upper j - reserve := by
  intro j
  have h := hGuard j
  have hN : N.box.IsNestedIn guard := N.nested
  have h' := hN j
  cases hs : side j <;> simp only [hs, Bool.false_eq_true, if_false, if_true] at h ⊢ <;> omega

theorem NativeOwnerReceiver.terminalBoxes_nested_of_reach
    {Q : Finset (Box 3)} {M a K gap height T mesh outerDepth : ℕ}
    {anchor : Site 3} {side : Fin 3 → Bool} {guard : HalfOpenLatticeBox 3}
    (N : NativeOwnerReceiver Q M a K gap height T mesh outerDepth anchor side guard)
    (f L : Fin 3 → ℕ) (hL : ∀ j, f j ≤ L j) (hR : ∀ j, (openCornerReach f L j : ℤ) ≤ N.hi j) :
    ∀ p, ((openCornerArenas anchor side f L).terminalBoxes p).IsNestedIn N.box := by
  intro p j
  have hlo := N.lo_nonpos j
  have hhi := hR j
  have hf := Int.ofNat_le.mpr (hL j)
  have hf0 := Int.natCast_nonneg (f j)
  have hL0 := Int.natCast_nonneg (L j)
  fin_cases p <;> fin_cases j <;>
    simp [NativeOwnerReceiver.box, OpenCornerArenas.terminalBoxes, openCornerArenas, openCornerRect,
      openCornerBox, openCornerReach, Nat.cast_add] at hf hlo hhi hf0 hL0 ⊢ <;> split_ifs <;> omega

theorem nativeWideLanding_tangents_inset
    (A R : HalfOpenLatticeBox 3) (T enlargement : ℕ) (fine coarse : Site 3)
    (reflected : Bool) (plane reserve : ℤ)
    (hMesh : reserve < (wideNativeGridScale T enlargement : ℤ)) (hR : R.IsNestedIn A)
    (hLabel : ∀ j ≠ (2 : Fin 3), fine j = wideNativeFineLabel enlargement (coarse j))
    (hRoom : ∀ j ≠ (2 : Fin 3),
      R.lower j ≤ (placedGridRoom (wideNativeGridScale T enlargement) coarse).lower j ∧
      (placedGridRoom (wideNativeGridScale T enlargement) coarse).upper j ≤ R.upper j) :
    ∀ j ≠ (2 : Fin 3), let S := nativeLandingRoom R T (wideNativeGridWing T enlargement) fine reflected plane
      A.lower j + reserve < S.lower j ∧ S.upper j < A.upper j - reserve := by
  intro j hj S
  have ⟨hl, hu⟩ := nativeLandingRoom_wideGrid_tangent R T enlargement fine coarse reflected plane j hj (hLabel j hj)
  rw [show S.lower j = (placedGridCore (wideNativeGridScale T enlargement) coarse).lower j from hl,
    show S.upper j = (placedGridCore (wideNativeGridScale T enlargement) coarse).upper j from hu]
  have hf := hR j
  have hr := hRoom j hj
  simp only [placedGridRoom, placedGridCore] at hr ⊢
  omega

end ContinuousRectangleTilings
