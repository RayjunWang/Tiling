import Theorems.RectangleTilingsActualBackwardEventChronology
import Theorems.RectangleTilingsEventRunRelease
import Theorems.RectangleTilingsReflectedActualUniformEventInputs

/-! Both halves use the original scheduled bands. Only the time
coordinate is reflected on the inward right half. -/

set_option autoImplicit false
set_option maxHeartbeats 7100000
noncomputable section

namespace ContinuousRectangleTilings.ScheduledDirectionalMovie

open ProjectedArray
open scoped Classical

variable {ι : Type} [DecidableEq ι] {P : Finset (Box 4)} {A : HalfOpenLatticeBox 4}
  {I : Finset ι} {B : ι → HalfOpenLatticeBox 4} {movie : Fin 4} {M : ℕ+}
  {kind : ι → DirectionalHoleKind movie} {bottom top length gap countBound maxWidth expansion a K : ℕ}
  (S : ScheduledDirectionalMovie P A I B movie M kind bottom top length gap countBound maxWidth expansion a K)

theorem inwardEvent_time (c : Finset (PhysicalMovieEvent ι)) (hc : c ∈ S.clusters)
    (hPark : 0 < S.recodingHeight) {start finish : ℤ} (T : LiteralMovieChronology start finish M)
    (k : Fin T.count) (hCell : T.cell k.val = (S.eventParkingSpan c).movieOriented (S.towardCollector c)) :
    let d := S.towardCollector c
    let birth := (S.band c).movieOriented d
    let park := (S.recodingInterval c).movieOriented d
    birth.lower = (T.cell k.val).lower ∧ birth.upper = park.lower ∧ park.upper = (T.cell k.val).upper ∧
    (M : ℕ) ≤ birth.width ∧ (M : ℕ) ∣ birth.width ∧
    park.width = S.recodingHeight ∧ 0 < park.width ∧ (M : ℕ) ∣ park.width ∧
    park.upper ≤ finish ∧ park.upper ≡ finish [ZMOD (M : ℤ)] := by
  intro d birth park
  have hBirth : (M : ℕ) ∣ birth.width := by
    rw [EventInterval.movieOriented_width]
    apply Int.natCast_dvd_natCast.mp
    rw [(S.band c).width_cast]
    have h := S.event_phases c hc
    exact Int.modEq_iff_dvd.mp (h.1.trans h.2.symm)
  have hBirthPos : 0 < birth.width := by
    rw [EventInterval.movieOriented_width]
    have h := (S.band_bounds c hc).2.1
    have he := (S.band c).width_cast
    exact Int.ofNat_lt.mp (by omega)
  have hWidth : park.width = S.recodingHeight := by
    rw [EventInterval.movieOriented_width, S.recodingInterval_width]
  have hCuts : birth.lower = (T.cell k.val).lower ∧ birth.upper = park.lower ∧
      park.upper = (T.cell k.val).upper := by
    have hSpan := S.eventParkingSpan_readback c
    rw [hCell]
    cases hd : S.towardCollector c <;>
      simp only [birth, park, d, hd, EventInterval.movieOriented, EventInterval.recodingWindow, recodingInterval,
        Bool.false_eq_true, if_false, if_true] at hSpan ⊢
    · exact ⟨congrArg Neg.neg hSpan.2.symm, trivial, congrArg Neg.neg hSpan.1.symm⟩
    · exact ⟨hSpan.1.symm, trivial, hSpan.2.symm⟩
  refine ⟨hCuts.1, hCuts.2.1, hCuts.2.2, Nat.le_of_dvd hBirthPos hBirth, hBirth,
    hWidth, hWidth.symm ▸ hPark, hWidth.symm ▸ S.recoding_periodic, ?_, ?_⟩
  · rw [hCuts.2.2]
    exact (T.cell_bounds k.isLt).2
  · rw [hCuts.2.2, T.cell_upper k.isLt]
    exact (T.phase _ (Nat.succ_le_of_lt k.isLt)).trans ((T.final ▸ T.phase T.count le_rfl).symm)

end ContinuousRectangleTilings.ScheduledDirectionalMovie

namespace ContinuousRectangleTilings.ScheduledMovieRealization

open ProjectedArray
open scoped Classical

variable {ι : Type} [DecidableEq ι] {P : Finset (Box 4)} {A : HalfOpenLatticeBox 4}
  {I : Finset ι} {B : ι → HalfOpenLatticeBox 4} {movie : Fin 4} {M : ℕ+}
  {kind : ι → DirectionalHoleKind movie} {bottom top length gap countBound maxWidth expansion a K : ℕ}
  {S : ScheduledDirectionalMovie P A I B movie M kind bottom top length gap countBound maxWidth expansion a K}
  (W : ScheduledMovieRealization S)

theorem inwardEvent_physical (c : Finset (PhysicalMovieEvent ι)) (hc : c ∈ S.clusters)
    (hPark : 0 < S.recodingHeight) {g0 B0 G : ℕ}
    (V : ScheduledWaitingInventory P A I B movie g0 B0 G kind (S.recodingInterval c).lower S.recodingHeight) :
    let d := S.towardCollector c
    let park := (S.recodingInterval c).movieOriented d
    let world := if d then W.wrappedPhysical else reflectRegion movie 0 W.wrappedPhysical
    let base := (projectedLatticeBox A movie).finsetCells
    let native := V.active.biUnion (fun p => (projectedLatticeBox (B p) movie).finsetCells)
    maskedMovieSlice movie (park.lower - 1) world base = native ∪ W.eventRunStationary c ∧
    Disjoint native (W.eventRunStationary c) ∧
    world ∩ extrudedRegion movie park.lower park.width base =
      extrudedRegion movie park.lower park.width native := by
  intro d park world base native
  let row := S.recodingInterval c
  have hH : row.lower + (S.recodingHeight : ℤ) = row.upper := by
    have h := row.width_cast
    rw [S.recodingInterval_width c] at h
    omega
  have hRaw := (W.wrappedPhysical_eventFreeGap_readback row.lower S.recodingHeight
    (by rw [hH]; exact S.recodingInterval_inside c hc)
    (by rw [hH]; exact S.recodingInterval_clear c hc)).trans V.reserve_readback.symm
  obtain ⟨hSlice, hDis⟩ := W.recoding_seam_physical_readback c hc hPark V
  refine ⟨?_, hDis, ?_⟩
  · unfold maskedMovieSlice at hSlice ⊢
    cases hd : S.towardCollector c
    · simp only [world, park, d, hd, EventInterval.movieOriented, Bool.false_eq_true, if_false]
      rw [projectedRegionSlice_reflect_movie]
      simp only [hd, Bool.false_eq_true, if_false] at hSlice
      have he : (0 : ℤ) - 1 - (-(S.recodingInterval c).upper - 1) = S.recodingEmitFace c := by
        simp only [ScheduledDirectionalMovie.recodingEmitFace, ScheduledDirectionalMovie.recodingInterval,
          EventInterval.recodingWindow, hd, Bool.false_eq_true, if_false]
        ring
      rwa [he]
    · simp only [world, park, d, hd, EventInterval.movieOriented, if_true]
      simp only [hd, if_true] at hSlice
      have he : (S.recodingInterval c).lower = S.recodingEmitFace c := by
        simp only [ScheduledDirectionalMovie.recodingEmitFace, ScheduledDirectionalMovie.recodingInterval,
          EventInterval.recodingWindow, hd, if_true]
      rwa [he]
  · have hWidth : park.width = S.recodingHeight := by
      rw [EventInterval.movieOriented_width, S.recodingInterval_width]
    rw [hWidth]
    cases hd : S.towardCollector c
    · have hReflect (U V : Finset (Site 4)) : reflectRegion movie 0 (U ∩ V) =
          reflectRegion movie 0 U ∩ reflectRegion movie 0 V := by
        ext u
        simp only [mem_reflectRegion, Finset.mem_inter]
      have he := congrArg (reflectRegion movie 0) hRaw
      rw [hReflect, reflectRegion_movie_extruded, reflectRegion_movie_extruded, hH, zero_sub] at he
      simpa only [world, park, d, hd, EventInterval.movieOriented, Bool.false_eq_true, if_false] using he
    · simpa only [world, park, d, hd, EventInterval.movieOriented, if_true] using hRaw

end ContinuousRectangleTilings.ScheduledMovieRealization
