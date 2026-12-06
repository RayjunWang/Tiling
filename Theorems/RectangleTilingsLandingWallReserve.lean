import Theorems.RectangleTilingsNativeTrackWallReserve
import Theorems.RectangleTilingsStartingCollarTrimmedInput
import Theorems.RectangleTilingsNativeLandingChart

/-! Late landing planes and literal trimmed inputs respect the early wall reserve. -/
set_option autoImplicit false
set_option maxHeartbeats 4000000

namespace ContinuousRectangleTilings

open RectilinearNetworkSkeleton

theorem StartingColumnCollar.far_eligible
    (C : StartingColumnCollar) (A R : HalfOpenLatticeBox 3)
    (reserve : ℤ) (hReserve : 0 ≤ reserve)
    (hF : ∀ j, reserve < (C.footprintWidth j : ℤ))
    (hL : ∀ j, C.bufferedWidths j ≤ C.carrierWidth j)
    (hNear : ∀ j, if C.reflected j then C.anchor j = A.upper j ∨ C.anchor j < A.upper j - reserve
      else C.anchor j = A.lower j ∨ A.lower j + reserve < C.anchor j)
    (hFar : ∀ j, if C.reflected j then A.lower j + reserve < R.lower j else R.upper j < A.upper j - reserve)
    (hNest : ∀ k, (C.far k).IsNestedIn R) :
    ∀ k, EarlyWallReserve.EligibleBox A (C.far k) reserve := by
  have hBig (j : Fin 3) : C.footprintWidth j ≤ C.bufferedWidths j := by
    fin_cases j <;> simp [StartingColumnCollar.bufferedWidths]
  have hB (j : Fin 3) : reserve < (C.bufferedWidths j : ℤ) :=
    (hF j).trans_le (Int.ofNat_le.mpr (hBig j))
  have hC (j : Fin 3) : reserve < (C.carrierWidth j : ℤ) :=
    (hB j).trans_le (Int.ofNat_le.mpr (hL j))
  intro k
  fin_cases k
  · change EarlyWallReserve.EligibleBox A (openCornerRect C.anchor C.reflected 0 (C.footprintWidth 0)
      (C.bufferedWidths 1) (C.carrierWidth 1) 0 (C.carrierWidth 2)) reserve
    apply EarlyWallReserve.openCornerBox_eligible A R _ _ _ _ reserve hNear hFar (hNest 0) _ _ hReserve
    · intro j; fin_cases j
      · exact Or.inl rfl
      · exact Or.inr (hB 1)
      · exact Or.inl rfl
    · intro j; fin_cases j
      · exact Or.inr (hF 0)
      · exact Or.inr (hC 1)
      · exact Or.inr (hC 2)
  · change EarlyWallReserve.EligibleBox A (openCornerRect C.anchor C.reflected 0 (C.footprintWidth 0)
      0 (C.bufferedWidths 1) (C.bufferedWidths 2) (C.carrierWidth 2)) reserve
    apply EarlyWallReserve.openCornerBox_eligible A R _ _ _ _ reserve hNear hFar (hNest 1) _ _ hReserve
    · intro j; fin_cases j
      · exact Or.inl rfl
      · exact Or.inl rfl
      · exact Or.inr (hB 2)
    · intro j; fin_cases j
      · exact Or.inr (hF 0)
      · exact Or.inr (hB 1)
      · exact Or.inr (hC 2)

/-- The common delivery cut is farther in than the already inset far room.
The delivery column uses the room's core on both tangent axes. -/
theorem nativeDeliveryAndLanding_eligible
    (A R : HalfOpenLatticeBox 3) (T wing : ℕ) (p : Site 3) (side : Bool)
    (plane reserve : ℤ)
    (hOld : ∀ j, A.lower j + reserve < (placedGridRoom T p).lower j ∧
      (placedGridRoom T p).upper j < A.upper j - reserve)
    (hBefore : (placedGridRoom T p).IsNestedIn (nativeBeforeLanding R side plane))
    (hFar : if side then A.lower 2 + reserve < R.lower 2 else R.upper 2 < A.upper 2 - reserve)
    (hLand : ∀ j ≠ (2 : Fin 3), A.lower j + reserve < (nativeLandingRoom R T wing p side plane).lower j ∧
      (nativeLandingRoom R T wing p side plane).upper j < A.upper j - reserve)
    (hColumn : ∀ j, (nativeDeliveryColumn (nativeBeforeLanding R side plane) T p side).lower j ≤
      (nativeDeliveryColumn (nativeBeforeLanding R side plane) T p side).upper j)
    (hLanding : ∀ j, (nativeLandingRoom R T wing p side plane).lower j ≤
      (nativeLandingRoom R T wing p side plane).upper j) :
    EarlyWallReserve.EligibleBox A (nativeDeliveryColumn (nativeBeforeLanding R side plane) T p side) reserve ∧
    EarlyWallReserve.EligibleBox A (nativeLandingRoom R T wing p side plane) reserve := by


  have hRoom := hOld 2
  have hBefore' := hBefore 2
  have hLanding' := hLanding 2
  have hnT := Int.natCast_nonneg T
  have hPlane : A.lower 2 + reserve < plane ∧ plane < A.upper 2 - reserve := by
    cases hs : side <;>
      simp only [hs, Bool.false_eq_true, if_true, if_false, nativeBeforeLanding,
        nativeLandingRoom, HalfOpenLatticeBox.axisSlab, Function.update_self] at hFar hLanding' hBefore' <;> omega
  constructor
  · apply EarlyWallReserve.eligibleBox_of_inset
    intro j
    refine ⟨?_, hColumn j, ?_⟩
    all_goals
      by_cases hj : j = (2 : Fin 3)
      · subst j
        cases hs : side <;>
          simp only [Bool.false_eq_true, if_false, if_true, nativeDeliveryColumn, nativeDeliveryEnd,
            nativeBeforeLanding, HalfOpenLatticeBox.axisSlab, Function.update_self] <;> omega
      · have h := hOld j
        simp only [nativeDeliveryColumn, HalfOpenLatticeBox.axisSlab, Function.update_of_ne hj,
          placedGridCore, placedGridRoom] at h ⊢
        omega
  · apply EarlyWallReserve.eligibleBox_of_inset
    intro j
    refine ⟨?_, hLanding j, ?_⟩
    all_goals
      by_cases hj : j = (2 : Fin 3)
      · subst j
        cases hs : side <;>
          simp only [hs, Bool.false_eq_true, if_false, if_true, nativeLandingRoom,
            HalfOpenLatticeBox.axisSlab, Function.update_self] at hFar ⊢ <;> omega
      · first | exact (hLand j hj).1 | exact (hLand j hj).2

end ContinuousRectangleTilings
