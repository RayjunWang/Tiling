import Theorems.RectangleTilingsWideNativeExitFamily
import Theorems.RectangleTilingsNativeLandingPlacement

/-! Actual width and reach budgets when both legs of the native path are widened. -/
set_option autoImplicit false
set_option maxHeartbeats 3200000
noncomputable section

namespace ContinuousRectangleTilings

open RectilinearNetworkSkeleton

/-- Later widening pays for the larger turn as well as the original
straight leg. The width of the native opening depends on `T` and
`pad`, and the extra travel depends on the late blocked-label count. -/
def paddedWideLandingBudget (T enlargement fat tagBound banBound : ℕ) : ℕ :=
  let wing := wideNativeGridWing T enlargement
  let search := banBound + tagBound + 1
  let labelSpace := search * (8 * enlargement + 1) + tagBound
  max (wing + fat + search * (4 * wideNativeGridScale T enlargement) + 3 * T)
    (3 * (wing + fat) + (banBound + labelSpace + 1) * (4 * T) + 3 * T)

/-- Separated late phases and the full oriented inequalities needed
for a wide landing. The bent cut includes the wing itself, and the
physical padded hull pays for both the shifted cut and the turn. -/
theorem exists_paddedWideNativeLandingFamily {I : Type} [Fintype I]
    (banned : Fin 3 → Finset ℤ) (T pad fat extra enlargement tagBound banBound : ℕ)
    (F : I → HalfOpenLatticeBox 3) (f L : I → Fin 3 → ℕ) (s : I → Fin 3 → Bool)
    (axis : I → Fin 3) (hT : 0 < T) (hI : Fintype.card I ≤ tagBound)
    (hBan : ∀ j, (banned j).card ≤ banBound) (hAxis : ∀ t, axis t ≠ 2)
    (hFit : ∀ t j, 14 * T + 3 * pad ≤ f t j)
    (hNest : ∀ t j, f t j ≤ L t j)
    (hExtra : paddedWideLandingBudget T enlargement fat tagBound banBound ≤ extra) :
    let wing := wideNativeGridWing T enlargement
    let cut (t : I) := ((openCornerReach (f t) (L t) (openCornerTurnAxis (axis t)) + fat + wing : ℕ) : ℤ)
    let J := Fin ((banBound + Fintype.card I + 1) * (8 * enlargement + 1) + Fintype.card I)
    ∃ (X : ∀ t, FixedApertureBentExit J banned T pad (wing + fat) fat extra
      (F t) (f t) (L t) (s t) (axis t) (cut t)) (coarse : I → Site 3),
      (∀ t j, j ≠ (2 : Fin 3) → (X t).far j = wideNativeFineLabel enlargement (coarse t j) ∧
        (X t).far j ∉ banned j) ∧
      (∀ j ≠ (2 : Fin 3), Function.Injective fun t => coarse t j) ∧
      (∀ t, cut t + ((X t).turn : ℤ) + 3 * (T : ℤ) ≤
        (openCornerReach (f t) (L t) (openCornerTurnAxis (axis t)) : ℤ) + extra) ∧
      ∀ t j, j ≠ (2 : Fin 3) →
        let r := (openCornerReach (f t) (L t) j : ℤ)
        let z := if j = axis t then r + ((X t).native.span : ℤ) else cut t + ((X t).turn : ℤ)
        r + (fat : ℤ) + wing ≤ z + (T : ℤ) ∧
          z + 2 * (T : ℤ) + wing + fat ≤ r + extra := by
  intro wing cut J
  have he (t : I) (j : Fin 3) (_ : j ≠ axis t) :
      openCornerNativeOffset T pad (axis t) j + 7 * T + pad ≤ f t j := by
    have hh := hFit t j
    unfold openCornerNativeOffset
    split <;> omega
  have hR (t : I) (j : Fin 3) : f t j ≤ openCornerReach (f t) (L t) j := by
    fin_cases j
    · exact hNest t 0
    · exact Nat.le_add_left _ _
    · exact hNest t 2
  have hCut (t : I) : (f t (openCornerTurnAxis (axis t)) : ℤ) ≤ cut t := by
    exact Int.ofNat_le.mpr ((hR t _).trans ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _)))
  have hSearch : banBound + Fintype.card I + 1 ≤ banBound + tagBound + 1 := by omega
  have hB : wing + fat + (banBound + Fintype.card I + 1) * (4 * wideNativeGridScale T enlargement) + 3 * T ≤ extra :=
    (Nat.add_le_add_right (Nat.add_le_add_left (Nat.mul_le_mul_right _ hSearch) _) _).trans
      ((le_max_left _ _).trans hExtra)
  obtain ⟨X, coarse, hPhase, hDist⟩ := exists_wideNativeFixedApertureBentExitFamily
    banned T pad (wing + fat) fat extra enlargement banBound F f L s axis cut hT hBan hAxis he hCut hB
  let labelSpace := (banBound + tagBound + 1) * (8 * enlargement + 1) + tagBound
  let travel := (banBound + labelSpace + 1) * (4 * T)
  have hCards : Fintype.card J ≤ labelSpace := by
    change Fintype.card (Fin ((banBound + Fintype.card I + 1) * (8 * enlargement + 1) + Fintype.card I)) ≤ _
    rw [Fintype.card_fin]
    exact Nat.add_le_add (Nat.mul_le_mul_right _ hSearch) hI
  have hTravel (j : Fin 3) : ((banned j).card + Fintype.card J + 1) * (4 * T) ≤ travel :=
    Nat.mul_le_mul_right _ (Nat.add_le_add_right (Nat.add_le_add (hBan j) hCards) _)
  have hSpan (t : I) : (X t).native.span < wing + fat + travel :=
    (X t).span_lt.trans_le (Nat.add_le_add_left (hTravel (axis t)) (wing + fat))
  have hTurn (t : I) : (X t).turn < fat + travel :=
    (X t).turn_lt.trans_le (Nat.add_le_add_left (hTravel (openCornerTurnAxis (axis t))) _)
  have hRoom : 3 * (wing + fat) + travel + 3 * T ≤ extra := (le_max_right _ _).trans hExtra
  have hRoomZ : 3 * ((wing : ℤ) + fat) + (travel : ℤ) + 3 * (T : ℤ) ≤ extra := by exact_mod_cast hRoom
  have hTurnZ (t : I) : ((X t).turn : ℤ) < (fat : ℤ) + travel := by exact_mod_cast hTurn t
  refine ⟨X, coarse, hPhase, hDist, ?_, ?_⟩
  · intro t
    simp only [cut, Nat.cast_add]
    have h := hTurnZ t
    omega
  · intro t j hj r z
    rcases horizontal_eq_normal_or_turn (hAxis t) hj with he | he
    · subst j
      have hTlo : ((wing : ℤ) + fat) ≤ ((X t).native.span : ℤ) := by exact_mod_cast (X t).native.span_min
      have hThi : ((X t).native.span : ℤ) < (wing : ℤ) + fat + travel := by exact_mod_cast hSpan t
      simp only [z, if_true]
      constructor <;> omega
    · subst j
      have h := hTurnZ t
      dsimp only [z, r]
      rw [if_neg (openCornerTurnAxis_ne _)]
      simp only [cut, Nat.cast_add]
      constructor <;> omega

end ContinuousRectangleTilings
