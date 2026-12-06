import Theorems.RectangleTilingsEarlyWallReserveCompression
import Theorems.RectangleTilingsNativeArmCore

/-! The early raw F/G and literal arm cuts qualify for the fixed wall reserve. -/

set_option autoImplicit false
set_option maxHeartbeats 4600000

namespace ContinuousRectangleTilings

def EarlyWallReserve.EligibleBox {d : ℕ} (A R : HalfOpenLatticeBox d) (reserve : ℤ) : Prop :=
  ∀ j, EligibleCut (A.lower j) (A.upper j) reserve (R.lower j) ∧
    EligibleCut (A.lower j) (A.upper j) reserve (R.upper j)

theorem EarlyWallReserve.openCornerBox_eligible (A R : HalfOpenLatticeBox 3)
    (anchor : Site 3) (side : Fin 3 → Bool) (lo hi : Site 3) (reserve : ℤ)
    (hNear : ∀ j, if side j then anchor j = A.upper j ∨ anchor j < A.upper j - reserve
      else anchor j = A.lower j ∨ A.lower j + reserve < anchor j)
    (hFar : ∀ j, if side j then A.lower j + reserve < R.lower j else R.upper j < A.upper j - reserve)
    (hNested : (openCornerBox anchor side lo hi).IsNestedIn R)
    (hLo : ∀ j, lo j = 0 ∨ reserve < lo j) (hHi : ∀ j, hi j = 0 ∨ reserve < hi j)
    (hReserve : 0 ≤ reserve) : EligibleBox A (openCornerBox anchor side lo hi) reserve := by
  intro j
  have hNear' := hNear j
  have hFar' := hFar j
  have hNest := hNested j
  have hl := hLo j
  have hu := hHi j
  unfold EligibleCut
  cases hs : side j
  · simp only [hs, Bool.false_eq_true, if_false, openCornerBox] at hNear' hFar' hNest ⊢
    constructor
    · rcases hNear' with hn | hn <;> rcases hl with he | he <;> omega
    · rcases hNear' with hn | hn <;> rcases hu with he | he <;> omega
  · simp only [hs, if_true, openCornerBox] at hNear' hFar' hNest ⊢
    constructor
    · rcases hNear' with hn | hn <;> rcases hu with he | he <;> omega
    · rcases hNear' with hn | hn <;> rcases hl with he | he <;> omega

/-- The source footprint and the two unsplit G pieces use only zero and
the actual positive early native widths in every oriented coordinate. -/
theorem openCornerTerminalBoxes_eligible (A R : HalfOpenLatticeBox 3) (a : Site 3)
    (s : Fin 3 → Bool) (f L : Fin 3 → ℕ) (reserve : ℤ) (hReserve : 0 ≤ reserve)
    (hF : ∀ j, reserve < (f j : ℤ)) (hL : ∀ j, f j ≤ L j)
    (hNear : ∀ j, if s j then a j = A.upper j ∨ a j < A.upper j - reserve
      else a j = A.lower j ∨ A.lower j + reserve < a j)
    (hFar : ∀ j, if s j then A.lower j + reserve < R.lower j else R.upper j < A.upper j - reserve)
    (hNest : ∀ t, ((openCornerArenas a s f L).terminalBoxes t).IsNestedIn R) :
    ∀ t, EarlyWallReserve.EligibleBox A ((openCornerArenas a s f L).terminalBoxes t) reserve := by
  intro t
  have bounds (j : Fin 3) : reserve < (L j : ℤ) := (hF j).trans_le (Int.ofNat_le.mpr (hL j))
  fin_cases t
  · change EarlyWallReserve.EligibleBox A (openCornerRect a s 0 (f 0) 0 (f 1) 0 (f 2)) reserve
    apply EarlyWallReserve.openCornerBox_eligible A R a s _ _ reserve hNear hFar (hNest 0) _ _ hReserve
    · intro j; fin_cases j <;> exact Or.inl rfl
    · intro j; fin_cases j <;> exact Or.inr (hF _)
  · change EarlyWallReserve.EligibleBox A (openCornerRect a s 0 (f 0) (f 1) (L 1) 0 (f 2)) reserve
    apply EarlyWallReserve.openCornerBox_eligible A R a s _ _ reserve hNear hFar (hNest 1) _ _ hReserve
    · intro j
      fin_cases j
      · exact Or.inl rfl
      · exact Or.inr (hF 1)
      · exact Or.inl rfl
    · intro j
      fin_cases j
      · exact Or.inr (hF 0)
      · exact Or.inr (bounds 1)
      · exact Or.inr (hF 2)
  · change EarlyWallReserve.EligibleBox A (openCornerRect a s 0 (f 0) 0 (L 1) (f 2) (L 2)) reserve
    apply EarlyWallReserve.openCornerBox_eligible A R a s _ _ reserve hNear hFar (hNest 2) _ _ hReserve
    · intro j
      fin_cases j
      · exact Or.inl rfl
      · exact Or.inl rfl
      · exact Or.inr (hF 2)
    · intro j
      fin_cases j
      · exact Or.inr (hF 0)
      · exact Or.inr (bounds 1)
      · exact Or.inr (bounds 2)

theorem FixedApertureBentExit.literalArmCore_eligible
    {J : Type} [Fintype J] {banned : Fin 3 → Finset ℤ}
    {T pad minSpan turnMargin extra : ℕ} {F : HalfOpenLatticeBox 3} {f L : Fin 3 → ℕ}
    {s : Fin 3 → Bool} {axis : Fin 3} {cut : ℤ}
    (X : FixedApertureBentExit J banned T pad minSpan turnMargin extra F f L s axis cut)
    (A R : HalfOpenLatticeBox 3) (reserve : ℤ) (hReserve : 0 ≤ reserve)
    (hPad : reserve < (pad : ℤ)) (hF : ∀ j, reserve < (f j : ℤ)) (hL : ∀ j, f j ≤ L j)
    (hNear : ∀ j, let a := openCornerAnchor F s
      if s j then a j = A.upper j ∨ a j < A.upper j - reserve else a j = A.lower j ∨ A.lower j + reserve < a j)
    (hFar : ∀ j, if s j then A.lower j + reserve < R.lower j else R.upper j < A.upper j - reserve)
    (hNest : X.native.literalArmCore.IsNestedIn R) : EarlyWallReserve.EligibleBox A X.native.literalArmCore reserve := by
  unfold StackedPhysicalExit.literalArmCore
  apply EarlyWallReserve.openCornerBox_eligible A R _ s _ _ reserve hNear hFar hNest _ _ hReserve
  · intro j
    by_cases hj : j = axis
    · subst j
      rw [if_pos (rfl : axis = axis)]
      change (if axis = 0 then (f 0 : ℤ) else L 1) = 0 ∨ reserve < (if axis = 0 then (f 0 : ℤ) else L 1)
      by_cases h : axis = 0
      · exact Or.inr (by simpa only [if_pos h] using hF 0)
      · exact Or.inr (by simpa only [if_neg h] using (hF 1).trans_le (Int.ofNat_le.mpr (hL 1)))
    · rw [if_neg hj]
      have h := (X.transverse j hj).1
      have hm : pad ≤ X.native.offset j := (Nat.le_add_right _ _).trans h
      exact Or.inr (hPad.trans_le (Int.ofNat_le.mpr hm))
  · intro j
    by_cases hj : j = axis
    · subst j
      rw [if_pos (rfl : axis = axis)]
      have h : f axis ≤ openCornerReach f L axis := by
        fin_cases axis
        · exact hL 0
        · exact Nat.le_add_left _ _
        · exact hL 2
      exact Or.inr ((hF axis).trans_le (Int.ofNat_le.mpr h))
    · rw [if_neg hj]
      have h := (X.transverse j hj).1
      have hm := Int.ofNat_le.mpr ((Nat.le_add_right _ _).trans h : pad ≤ X.native.offset j)
      exact Or.inr (by omega)

end ContinuousRectangleTilings
