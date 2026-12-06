import Theorems.RectangleTilingsActualDirectionalPrepared

/-! Read the selected cap room dimensions from the actual shared plan. -/

set_option autoImplicit false
set_option maxHeartbeats 16000000
noncomputable section

namespace ContinuousRectangleTilings.ActualDirectionalMoviePlan

open ProjectedArray
open scoped Classical

variable {P : Finset (Box 4)} {M : ℕ+} {movie : Fin 4}
  {U : ActualDirectionalMovieStartup P M movie} {R : ActualDirectionalPlanRequests} {K B0 : ℕ}

def macroWidth (L : ActualDirectionalMoviePlan U R K B0) : ℕ :=
  ((L.D.sizing R K).bankCount U.early K + 1) *
    (L.machine.spatial.bankSide + (L.bankMesh : ℕ) * L.machine.spatial.bankGap)

theorem cap_macro_width (L : ActualDirectionalMoviePlan U R K B0) :
    (M : ℕ) ∣ L.macroWidth ∧ 2 * L.cap.space ≤ L.macroWidth ∧
      max (max U.cap.attachedTop U.cap.standaloneTop) (max U.cap.capPad L.D.capCoarse) ≤ L.macroWidth := by
  have hM : (M : ℕ) ∣ (L.bankMesh : ℕ) := L.ordinary.hMeshM.trans L.bank_period_ordinary
  have hWidth := ActualMachineGridBankScalars.choose_lane_width M L.bankMesh U.machine L.machine.collars L.rooms
    B0 L.machine.width L.machine.depth L.machine.exteriorFat L.machine.exteriorClearance
    L.machine.budget.numerics.sourceGuard L.machine.budget.numerics.ambientMinimum
  rw [← L.machine.spatial_eq] at hWidth
  have hSide : (M : ℕ) ∣ L.machine.spatial.bankSide := by
    rw [hWidth.2]
    exact hM.trans (dvd_mul_right _ _)
  have hReserve : L.machine.spatial.reserveGap ≤ L.machine.spatial.bankGap := by
    rw [L.machine.spatial_eq]
    exact le_max_right _ _
  have hGap := (L.cap_space_reserve.trans hReserve).trans
    (Nat.le_mul_of_pos_left L.machine.spatial.bankGap L.bankMesh.pos)
  have hSize : 2 * L.cap.space ≤ L.macroWidth := by
    exact hGap.trans ((Nat.le_add_left _ _).trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)))
  exact ⟨dvd_mul_of_dvd_right (dvd_add hSide (hM.trans (dvd_mul_right _ _))) _, hSize,
    L.cap_space_floor.trans ((by omega : L.cap.space ≤ 2 * L.cap.space).trans hSize)⟩

theorem cap_endpoint_width (L : ActualDirectionalMoviePlan U R K B0) :
    (M : ℕ) ∣ L.machine.side ∧ 2 * L.cap.space ≤ L.machine.side ∧
      max U.cap.attachedTop (max U.cap.capPad L.D.capCoarse) ≤ L.machine.side := by
  obtain ⟨_, hRoom, hSpace⟩ := L.cap.roomSideFloor_bounds U.cap L.D.capCoarse
  exact ⟨L.machine.sidePeriod, hSpace.trans L.cap_side_base, hRoom.trans L.cap_side_base⟩

theorem cap_bank_clearance (L : ActualDirectionalMoviePlan U R K B0) :
    0 < L.machine.spatial.bankMargin ∧ U.cap.clearance ≤ L.machine.spatial.bankMargin ∧
      L.cap.sourceGap ≤ L.machine.spatial.bankGap :=
  ⟨(Nat.succ_pos _).trans_le L.cap_bank_margin, L.cap_clear_bank, L.cap_local_gap.trans L.bank_local_gap⟩

end ContinuousRectangleTilings.ActualDirectionalMoviePlan