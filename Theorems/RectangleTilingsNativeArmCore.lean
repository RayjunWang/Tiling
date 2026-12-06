import Theorems.RectangleTilingsNativeCoreDelivery
import Theorems.RectangleTilingsCohortCoreCover

/-! The actual periodic core inside each native F or G arm. -/

set_option autoImplicit false
set_option maxHeartbeats 2800000
noncomputable section

namespace ContinuousRectangleTilings

def nativeExitArm (a : Site 3) (s : Fin 3 → Bool) (f L : Fin 3 → ℕ) (axis : Fin 3) :
    HalfOpenLatticeBox 3 :=
  openCornerBox a s
    (fun j => if j = axis then (if axis = 0 then (f 0 : ℤ) else L 1) else 0)
    (fun j => if j = axis then (openCornerReach f L axis : ℤ) else f j)

theorem nativeExitArm_zero (a : Site 3) (s : Fin 3 → Bool) (f L : Fin 3 → ℕ) :
    nativeExitArm a s f L 0 = (openCornerArenas a s f L).fArm := by
  apply HalfOpenLatticeBox.ext
  all_goals
    funext j
    fin_cases j <;> simp [nativeExitArm, openCornerArenas, openCornerRect, openCornerReach, openCornerBox]

theorem nativeExitArm_one (a : Site 3) (s : Fin 3 → Bool) (f L : Fin 3 → ℕ) :
    nativeExitArm a s f L 1 = (openCornerArenas a s f L).gArm := by
  apply HalfOpenLatticeBox.ext
  all_goals
    funext j
    fin_cases j <;> simp [nativeExitArm, openCornerArenas, openCornerRect, openCornerReach, openCornerBox]

def StackedPhysicalExit.literalArmCore {T minSpan extra : ℕ}
    {F : HalfOpenLatticeBox 3} {f L : Fin 3 → ℕ} {s : Fin 3 → Bool} {axis : Fin 3}
    (E : StackedPhysicalExit T minSpan extra F f L s axis) : HalfOpenLatticeBox 3 :=
  openCornerBox (openCornerAnchor F s) s
    (fun j => if j = axis then (if axis = 0 then (f 0 : ℤ) else L 1) else E.offset j)
    (fun j => if j = axis then (openCornerReach f L axis : ℤ) else (E.offset j : ℤ) + 3 * (T : ℤ))

theorem StackedPhysicalExit.literalArmCore_periodic {T minSpan extra : ℕ}
    {F : HalfOpenLatticeBox 3} {f L : Fin 3 → ℕ} {s : Fin 3 → Bool} {axis : Fin 3}
    (E : StackedPhysicalExit T minSpan extra F f L s axis) (M : ℕ) (hMT : M ∣ T)
    (j : Fin 3) (hj : j ≠ axis) :
    (M : ℤ) ∣ E.literalArmCore.upper j - E.literalArmCore.lower j := by
  have h : E.literalArmCore.upper j - E.literalArmCore.lower j = 3 * (T : ℤ) := by
    simp [StackedPhysicalExit.literalArmCore, openCornerBox_width, hj]
  rw [h]
  exact (Int.natCast_dvd_natCast.mpr hMT).mul_left 3

theorem FixedApertureBentExit.literalArmShell
    {J : Type*} [Fintype J] {banned : Fin 3 → Finset ℤ}
    {T pad minSpan turnMargin extra : ℕ} {F : HalfOpenLatticeBox 3} {f L : Fin 3 → ℕ}
    {s : Fin 3 → Bool} {axis : Fin 3} {cut : ℤ}
    (X : FixedApertureBentExit J banned T pad minSpan turnMargin extra F f L s axis cut)
    (fat : ℕ) (hAxis : axis ≠ 2) (hT : fat ≤ T) (hPad : fat ≤ pad)
    (hf : fat ≤ f 1) (hL : f 0 + fat ≤ L 0) :
    StraightCorridorShell (nativeExitArm (openCornerAnchor F s) s f L axis)
      X.native.literalArmCore axis (fat : ℤ) := by
  have hKind : axis = 0 ∨ axis = 1 := by fin_cases axis <;> simp_all
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [nativeExitArm, StackedPhysicalExit.literalArmCore, openCornerBox]
  · simp [nativeExitArm, StackedPhysicalExit.literalArmCore, openCornerBox]
  · have h0 : (f 0 : ℤ) + (fat : ℤ) ≤ L 0 := by exact_mod_cast hL
    have h1 : (fat : ℤ) ≤ f 1 := Int.ofNat_le.mpr hf
    rcases hKind with he | he <;> subst axis
    all_goals simp [nativeExitArm, openCornerReach, openCornerBox_width]; omega
  · intro j hj c
    have ⟨hA, _, hZ⟩ := X.transverse j hj
    have hOffset : (fat : ℤ) ≤ X.native.offset j :=
      Int.ofNat_le.mpr (hPad.trans ((Nat.le_add_right _ _).trans hA))
    have hLast : (X.native.offset j : ℤ) + 3 * (T : ℤ) + fat ≤ f j := by
      exact_mod_cast (Nat.le_trans (Nat.add_le_add_left hPad (X.native.offset j + 3 * T)) hZ)
    have hT' : (fat : ℤ) ≤ T := Int.ofNat_le.mpr hT
    cases hs : s j <;> rcases c with _ | b
    all_goals
      first
      | simp [annularGridInterval, StackedPhysicalExit.literalArmCore, openCornerBox, hj, hs]
        omega
      | cases b <;>
          simp [annularGridInterval, nativeExitArm, StackedPhysicalExit.literalArmCore,
            openCornerBox, hj, hs] <;> omega

def FixedApertureBentExit.literalArmCoreCover
    {J : Type*} [Fintype J] {banned : Fin 3 → Finset ℤ}
    {T pad minSpan turnMargin extra : ℕ} {F : HalfOpenLatticeBox 3} {f L : Fin 3 → ℕ}
    {s : Fin 3 → Bool} {axis : Fin 3} {cut : ℤ}
    (X : FixedApertureBentExit J banned T pad minSpan turnMargin extra F f L s axis cut)
    (M fat : ℕ) (hAxis : axis ≠ 2) (hT : fat ≤ T) (hPad : fat ≤ pad)
    (hf : fat ≤ f 1) (hL : f 0 + fat ≤ L 0) (hMT : M ∣ T) :
    CohortCoreCover M fat X.native.literalArmCore.finsetCells :=
  (X.literalArmShell fat hAxis hT hPad hf hL).coreCohortCover le_rfl
    (X.native.literalArmCore_periodic M hMT)

/-- The same actual physical aperture is used inside the arm and on
the external first link. The boxes share the full transverse face. -/
theorem FixedApertureBentExit.literalArmCore_joins_link
    {J : Type*} [Fintype J] {banned : Fin 3 → Finset ℤ}
    {T pad minSpan turnMargin extra : ℕ} {F : HalfOpenLatticeBox 3} {f L : Fin 3 → ℕ}
    {s : Fin 3 → Bool} {axis : Fin 3} {cut : ℤ}
    (X : FixedApertureBentExit J banned T pad minSpan turnMargin extra F f L s axis cut) :
    FatRectangularFaceAdjacent (3 * (T : ℤ)) X.native.literalArmCore X.native.outerLink := by
  let C := X.native.literalArmCore
  let B := X.native.outerLink
  refine ⟨axis, ?_, ?_⟩
  · cases hs : s axis <;>
      simp [StackedPhysicalExit.literalArmCore, StackedPhysicalExit.outerLink,
        openCornerGridExitLink, openCornerBox, hs]
  · intro j hj
    have hEq : C.lower j = B.lower j ∧ C.upper j = B.upper j := by
      cases hs : s j <;>
        simp [C, B, StackedPhysicalExit.literalArmCore, StackedPhysicalExit.outerLink,
          openCornerGridExitLink, openCornerBox, Nat.cast_mul, hj, hs]
    rw [← hEq.1, ← hEq.2, min_self, max_self]
    simp [StackedPhysicalExit.literalArmCore, openCornerBox_width, hj]

end ContinuousRectangleTilings
