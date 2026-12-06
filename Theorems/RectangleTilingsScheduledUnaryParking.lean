import Theorems.RectangleTilingsEventUnaryParkingJoin
import Theorems.RectangleTilingsLiteralMovieClipReadback
import Theorems.RectangleTilingsScheduledRecodingIntervals
import Theorems.RectangleTilingsUnaryParkingChronology

/-!
# Unary parking in the scheduled collar

The original ports determine the direction of time. In either orientation
the collar begins at the emission face and has its actual scheduled
width. The number of slots is exactly the number of literal ports.
-/

set_option autoImplicit false
set_option maxHeartbeats 3500000
noncomputable section

namespace ContinuousRectangleTilings

open ProjectedArray
open scoped Classical

namespace EventInterval

def movieOriented (W : EventInterval) (forward : Bool) : EventInterval :=
  if forward then W else ⟨-W.upper, -W.lower, neg_le_neg W.ordered⟩

theorem movieOriented_width (W : EventInterval) (forward : Bool) :
    (W.movieOriented forward).width = W.width := by
  cases forward
  · apply Int.ofNat_inj.mp
    rw [EventInterval.width_cast, EventInterval.width_cast]
    change -W.lower - -W.upper = W.upper - W.lower
    ring
  · rfl

theorem movieOriented_finish_phase (W : EventInterval) (forward : Bool) (M : ℕ+)
    (h : (M : ℕ) ∣ W.width) :
    (W.movieOriented forward).upper ≡ (W.movieOriented forward).lower [ZMOD (M : ℤ)] := by
  have hDiv : (M : ℤ) ∣ ((W.movieOriented forward).width : ℤ) :=
    Int.natCast_dvd_natCast.mpr (W.movieOriented_width forward ▸ h)
  rw [EventInterval.width_cast] at hDiv
  exact (Int.modEq_iff_dvd.mpr hDiv).symm

end EventInterval

namespace ProjectedArray.LiteralMoviePorts

variable {M : ℕ+} {movie : Fin 4} {face : ℤ} {upper bound : ℕ} {forward : Bool}
  {U : Finset (Site 4)} (T : LiteralMoviePorts M movie face upper bound forward U)

def orientedParkingClip (p : Fin T.count) : PeriodicMovieClip M movie :=
  let X := T.asPeriodicMovieClip p
  X.atFace (if forward then X.start else -(X.start + (X.width : ℤ))) X.width

theorem orientedParkingClip_end (p : Fin T.count) :
    (T.orientedParkingClip p).start + ((T.orientedParkingClip p).width : ℤ) =
      if forward then face else -face := by
  have hStart := T.asPeriodicMovieClip_endpoints p
  change (if forward then (T.asPeriodicMovieClip p).start
    else -((T.asPeriodicMovieClip p).start + ((T.asPeriodicMovieClip p).width : ℤ))) +
    ((T.asPeriodicMovieClip p).width : ℤ) = _
  by_cases h : forward = true
  · simp only [if_pos h] at hStart ⊢
    change (T.asPeriodicMovieClip p).start = face - ((T.asPeriodicMovieClip p).width : ℤ) at hStart
    omega
  · simp only [if_neg h] at hStart ⊢
    omega

theorem orientedParkingClip_region (p : Fin T.count) :
    (T.orientedParkingClip p).movieCells =
      if forward then (T.box p).finsetCells else reflectRegion movie 0 (T.box p).finsetCells := by
  by_cases h : forward = true
  · rw [if_pos h, ← T.asPeriodicMovieClip_cells]
    simp only [orientedParkingClip, if_pos h]
    rfl
  · rw [if_neg h, ← T.asPeriodicMovieClip_cells]
    rw [PeriodicMovieClip.movieCells, PeriodicMovieClip.movieCells, reflectRegion_movie_extruded]
    simp only [orientedParkingClip, PeriodicMovieClip.atFace, if_neg h,
      zero_sub]

end ProjectedArray.LiteralMoviePorts

namespace ScheduledDirectionalMovie

variable {ι : Type} [DecidableEq ι] {P : Finset (Box 4)} {A : HalfOpenLatticeBox 4}
  {I : Finset ι} {B : ι → HalfOpenLatticeBox 4} {movie : Fin 4} {M : ℕ+}
  {kind : ι → DirectionalHoleKind movie} {bottom top length gap countBound maxWidth expansion a K : ℕ}
  (S : ScheduledDirectionalMovie P A I B movie M kind bottom top length gap countBound maxWidth expansion a K)

theorem exists_unaryParkingChronology_at_recodingInterval
    (minimum : ℕ) :
    ∃ slot : ℕ, 0 < slot ∧ minimum ≤ slot ∧ (M : ℕ) ∣ slot ∧
    ∀ (C : Finset (PhysicalMovieEvent ι)) {upper bound : ℕ} {U : Finset (Site 4)}
      (T : LiteralMoviePorts M movie (S.recodingEmitFace C) upper bound (S.towardCollector C) U),
      0 < T.count → bound * slot ≤ S.recodingHeight →
      let W := (S.recodingInterval C).movieOriented (S.towardCollector C)
      ∃ D : LiteralMovieChronology W.lower W.upper M,
        D.count = (Finset.univ : Finset (Fin T.count)).card ∧
        (∀ k < D.count, slot ≤ (D.cell k).width) ∧
        (∀ k, k + 1 < D.count → (D.cell k).width = slot) ∧
        (∀ p, (T.orientedParkingClip p).start + ((T.orientedParkingClip p).width : ℤ) = W.lower) := by
  obtain ⟨slot, hSlot, hMin, hPeriod, build⟩ := exists_uniformUnaryParkingChronology M minimum
  refine ⟨slot, hSlot, hMin, hPeriod, ?_⟩
  intro C upper bound U T hT hRoom W
  have hWidth : W.width = S.recodingHeight :=
    ((S.recodingInterval C).movieOriented_width (S.towardCollector C)).trans (S.recodingInterval_width C)
  have hFit : T.count * slot ≤ W.width := by
    rw [hWidth]
    exact (Nat.mul_le_mul_right _ T.count_le).trans hRoom
  have hPhase : W.upper ≡ W.lower [ZMOD (M : ℤ)] := by
    apply EventInterval.movieOriented_finish_phase
    rw [S.recodingInterval_width C]
    exact S.recoding_periodic
  obtain ⟨D, hCount, hWidths, hEarly⟩ := build T.count W.lower W.upper (Or.inl hT)
    ((Int.ofNat_le.mpr hFit).trans_eq W.width_cast) hPhase
  refine ⟨D, by simpa only [Finset.card_univ, Fintype.card_fin] using hCount, hWidths, hEarly, ?_⟩
  intro p
  rw [T.orientedParkingClip_end p]
  by_cases h : S.towardCollector C = true
  · simp only [W, recodingInterval, EventInterval.recodingWindow, EventInterval.movieOriented,
      recodingEmitFace, if_pos h]
  · simp only [W, recodingInterval, EventInterval.recodingWindow, EventInterval.movieOriented,
      recodingEmitFace, if_neg h]

end ScheduledDirectionalMovie
end ContinuousRectangleTilings
