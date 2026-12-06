import Theorems.RectangleTilingsPreparedNeutralCapGeometry

/-! Specialize neutral cap obstacle geometry to the exact widths and
clearances already selected by the directional movie plan. -/
set_option autoImplicit false
set_option maxHeartbeats 6500000
noncomputable section

namespace ContinuousRectangleTilings.ActualDirectionalMoviePlan.Prepared

open ProjectedArray

variable {P : Finset (Box 4)} {M : ℕ+} {movie : Fin 4}
  {U : ActualDirectionalMovieStartup P M movie} {R : ActualDirectionalPlanRequests} {K B0 : ℕ}
  {L : ActualDirectionalMoviePlan U R K B0}
  {ι : Type} [DecidableEq ι] {A : HalfOpenLatticeBox 4} {I : Finset ι}
  {B : ι → HalfOpenLatticeBox 4} {kind : ι → DirectionalHoleKind movie} {top : ℕ}
  {S : ScheduledDirectionalMovie P A I B movie M kind U.floor.bottom top L.ScheduledLength
    (L.machine.schedule.gap K) K (L.machine.schedule.maxWidth K B0) (L.machine.schedule.expansion B0) U.early.oldSide U.early.oldCount}
  {W : ScheduledMovieRealization S} {phase : Site 3} {clearance size : ℕ}
  (V : L.Prepared W phase clearance size)

abbrev wideNeutralCutoff := capWideEarlyCutoff U.palette_twoAxis M U.palette_period U.cap_aperture_pos U.primitive_cap_outlet

abbrev wideNeutralGap := 2 * L.wideCap.reach + max L.cap.space L.wideCap.pairGap

theorem neutralWideCapGeometry_from_plan (event : Fin (ActualOutsideMovieScalars.eventSlots K)) :
    V.NeutralWideCapGeometry event L.wideCap.reach (wideNeutralGap (L := L)) (wideNeutralCutoff (U := U)) := by
  have hBank : L.rooms.laneSide ≤ L.machine.spatial.bankSide := by
    have h := ActualMachineGridBankScalars.choose_lane_width M L.bankMesh U.machine L.machine.collars L.rooms B0
      L.machine.width L.machine.depth L.machine.exteriorFat L.machine.exteriorClearance
      L.machine.budget.numerics.sourceGuard L.machine.budget.numerics.ambientMinimum
    rw [← L.machine.spatial_eq] at h
    rw [h.2]
    exact ((le_max_left _ _).trans (Nat.le_succ _)).trans (Nat.le_mul_of_pos_left _ L.bankMesh.pos)
  have hMacro : L.machine.spatial.bankSide ≤ wideMacroSide (L := L) :=
    (Nat.le_add_right _ _).trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
  have hWidth : wideNeutralCutoff (U := U) ≤ L.wideCap.reach := by
    have hReach : L.wideCap.collarMargin ≤ L.wideCap.reach := by
      rw [L.wideCap_eq]
      exact Nat.le_add_right _ _
    exact ((le_max_left _ _).trans L.wide_cap_shoulder).trans hReach
  have hArray : L.wideCap.reach ≤ L.wideCap.arrayGap := by
    have h := L.wide_cap_array_pair
    omega
  have hPack : L.wideCap.arrayGap ≤ footprintPackingWidth M U.scale L.wideCap.arrayGap L.D.capArrays := by
    unfold footprintPackingWidth
    omega
  have hRoom : wideNeutralCutoff (U := U) ≤ L.machine.side :=
    (hWidth.trans hArray).trans (hPack.trans L.cap_array_room)
  have hAvailable : L.wideCap.reach ≤ L.machine.ambient := by
    have h := L.wide_cap_ambient_full
    omega
  exact V.neutralWideCapGeometry event _ _ _ L.wide_cap_bank_margin
    (by have h := L.wide_cap_wall_full; omega) ((Nat.le_add_right _ _).trans L.wide_cap_bank_gap)
    L.wide_cap_room_margin_full (L.wide_cap_lane_side.trans (hBank.trans hMacro)) hRoom
    (fun j => (Int.ofNat_le.mpr (hWidth.trans (hAvailable.trans (L.machine.scheduleAmbient.trans V.size_le)))).trans
      (V.ambient (movie.succAbove j)))

end ContinuousRectangleTilings.ActualDirectionalMoviePlan.Prepared
