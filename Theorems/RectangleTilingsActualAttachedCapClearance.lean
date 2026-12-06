import Theorems.RectangleTilingsActualPreparedStandaloneCap
import Theorems.RectangleTilingsActualCapCrossingGuards
import Theorems.RectangleTilingsEventRunWallAtlas

/-! The cap clears every original event column and complete protected run,
and the ordinary array rooms are protected to their full collar depth. -/

set_option autoImplicit false
set_option maxHeartbeats 12500000
noncomputable section

namespace ContinuousRectangleTilings.ActualDirectionalMoviePlan.Prepared.CapEmission

open ProjectedArray ScheduledMovieRealization
open scoped Classical

variable {P : Finset (Box 4)} {M : ℕ+} {movie : Fin 4}
  {U : ActualDirectionalMovieStartup P M movie} {R : ActualDirectionalPlanRequests}
  {K B0 : ℕ} {L : ActualDirectionalMoviePlan U R K B0}
  {ι : Type} [DecidableEq ι] {A : HalfOpenLatticeBox 4} {I : Finset ι}
  {B : ι → HalfOpenLatticeBox 4} {kind : ι → DirectionalHoleKind movie} {top : ℕ}
  {S : ScheduledDirectionalMovie P A I B movie M kind U.floor.bottom top L.ScheduledLength
    (L.machine.schedule.gap K) K (L.machine.schedule.maxWidth K B0) (L.machine.schedule.expansion B0)
    U.early.oldSide U.early.oldCount}
  {W : ScheduledMovieRealization S} {phase : Site 3} {clearance size : ℕ}
  {V : L.Prepared W phase clearance size} {T : UpperCapRecodingWindow S}
  {event : Fin (ActualOutsideMovieScalars.eventSlots K)}
  (E : V.CapEmission T (some event))

theorem clears_event_room (p : E.Key) (r : Fin (M : ℕ)) :
    (E.source p).footprint.SeparatedBy (V.grid.room (some event, true, r)) (L.cap.eventPadding : ℤ) := by
  obtain ⟨j, h⟩ := E.sourceEvent p event rfl r
  refine ⟨j, ?_⟩
  change (E.source p).footprint.upper j + (L.cap.eventPadding : ℤ) ≤
      (V.grid.room (some event, true, r)).lower j ∨
    (V.grid.room (some event, true, r)).upper j + (L.cap.eventPadding : ℤ) ≤ (E.source p).footprint.lower j
  change (E.source p).footprint.upper j + 0 ≤
      (V.grid.room (some event, true, r)).lower j - (L.cap.eventPadding : ℤ) ∨
    (V.grid.room (some event, true, r)).upper j + (L.cap.eventPadding : ℤ) + 0 ≤ (E.source p).footprint.lower j at h
  exact h.imp (fun hp => by omega) (fun hp => by omega)

theorem clears_event_array {A' : ArrayBoundary P movie U.scale}
    (hNest : ∀ q ∈ A'.carriers, ∃ r : Fin (M : ℕ),
      (arrayFootprint movie (A'.atom q) U.scale).IsNestedIn (V.grid.room (some event, true, r)))
    (p : E.Key) (q : ArrayCarrier P) (hq : q ∈ A'.carriers) :
    (E.source p).footprint.SeparatedBy (arrayFootprint movie (A'.atom q) U.scale) (L.cap.space : ℤ) := by
  obtain ⟨r, hr⟩ := hNest q hq
  exact ((E.clears_event_room p r).symm.subbox_left hr).symm.lower_gap (Int.ofNat_le.mpr L.capPadding)

theorem clears_crossing (p : E.Key) (q : ι) (hq : q ∈ physicalMovieBandInventory I B movie T.crossing) :
    (E.source p).footprint.SeparatedBy (projectedLatticeBox (W.physicalBox q) movie) (L.cap.space : ℤ) := by
  have hWidth := L.lookWidth_space
  have hNonneg := Int.natCast_nonneg L.cap.space
  exact (E.output.clear_crossing_physical_inventory p q hq).lower_gap (le_min le_rfl (by omega))

theorem clears_attached_band
    (c : Finset (PhysicalMovieEvent ι)) (hc : c ∈ S.clusters) (hFace : T.window.upper = (S.band c).lower)
    (p : E.Key) (q : ι) (hq : q ∈ physicalMovieBandInventory I B movie (S.band c)) :
    (E.source p).footprint.SeparatedBy (projectedLatticeBox (W.physicalBox q) movie) (L.cap.space : ℤ) := by
  obtain ⟨hI, z, hz, hq⟩ := (mem_physicalMovieBandInventory I B movie (S.band c) q).mp hq
  apply E.clears_crossing
  exact (mem_physicalMovieBandInventory I B movie T.crossing q).mpr ⟨hI, z,
    ⟨by change T.window.upper ≤ z; rw [hFace]; exact hz.1, hz.2.trans_le (S.band_bounds c hc).2.2.1⟩, hq⟩

theorem clears_attached_run
    (c : Finset (PhysicalMovieEvent ι)) (hc : c ∈ S.clusters)
    (hFace : T.window.upper = (S.band c).lower)
    (p : E.Key) (r : ↥(W.eventAssignedRuns c)) :
    (E.source p).footprint.SeparatedBy (W.eventRunBase r.val) (L.cap.space : ℤ) := by
  let q := r.val.val
  have hAssign : S.assign r.val = c := (Finset.mem_filter.mp r.property).2
  have hI : q ∈ I := r.val.property.1
  have hP (j : Fin 4) : (B q).lower j < (B q).upper j :=
    sub_pos.mp ((Int.ofNat_lt.mpr U.early.minimum_pos).trans_le ((V.geom q hI).minimum_width j))
  change (E.source p).footprint.SeparatedBy (projectedLatticeBox (W.packet r.val).reserve movie) (L.cap.space : ℤ)
  rw [← W.physicalBox_eq_run]
  by_cases hTop : (B q).upper movie = A.upper movie
  · exact E.output.clear_cap_physical_inventory p q
      ((mem_physicalCapInventory I A B movie true q).mpr ⟨hI, hTop⟩)
  apply E.clears_attached_band c hc hFace p q
  apply (mem_physicalMovieBandInventory I B movie (S.band c) q).mpr
  let D := W.packet r.val
  have hLo : runBandLower A movie U.floor.bottom (S.band c) ≤ D.reserve.lower movie :=
    (congrArg (fun b => runBandLower A movie U.floor.bottom (S.band b)) hAssign).symm.le.trans D.geometry.in_band.1
  have hUp : D.reserve.upper movie = directionalRunWindowUpper A (B q) movie (S.band c) :=
    D.geometry.movie_window.2.trans (congrArg (fun b => directionalRunWindowUpper A (B q) movie (S.band b)) hAssign)
  have hLength : (0 : ℤ) < L.ScheduledLength := by
    apply Int.natCast_pos.mpr
    have hp := U.stage_pos
    unfold ScheduledLength
    omega
  have hBandStart : (S.band c).lower ≠ A.lower movie + (U.floor.bottom : ℤ) := by
    have hColl := T.after_collector
    have hLower := S.time.within.1
    have hOrder := T.window.ordered
    omega
  have hLow : (S.band c).lower ≤ (B q).lower movie := by
    rw [runBandLower, if_neg hBandStart] at hLo
    exact hLo.trans (D.geometry.contains_hole movie).1
  have hHigh : (B q).upper movie ≤ (S.band c).upper := by
    rw [directionalRunWindowUpper, if_neg hTop] at hUp
    exact (D.geometry.contains_hole movie).2.2.trans_eq hUp
  exact ⟨hI, (B q).lower movie, ⟨hLow, (hP movie).trans_le hHigh⟩, ⟨le_rfl, hP movie⟩⟩

end ContinuousRectangleTilings.ActualDirectionalMoviePlan.Prepared.CapEmission
