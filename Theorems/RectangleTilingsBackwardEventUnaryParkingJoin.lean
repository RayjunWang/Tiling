import Theorems.RectangleTilingsEventUnaryParkingJoin
import Theorems.RectangleTilingsArrayMovieReflection
import Theorems.RectangleTilingsScheduledUnaryParking

/-!
# Exact backward handoff from a parking collar to its original event

The reflection returns both stages to their literal position in the
real movie. The set of positive connector cells remains one inventory,
including the event's complete originally emitted terminals.
-/

set_option autoImplicit false
set_option maxHeartbeats 4900000
noncomputable section

namespace ContinuousRectangleTilings

open ProjectedArray
open scoped Classical

theorem ProjectedArray.LiteralMoviePorts.orientedParkingClip_familyCover
    {M : ℕ+} {movie : Fin 4} {face : ℤ} {upper bound : ℕ}
    {forward : Bool} {U : Finset (Site 4)} (T : LiteralMoviePorts M movie face upper bound forward U) :
    (Finset.univ : Finset (Fin T.count)).biUnion (fun p => (T.orientedParkingClip p).movieCells) =
      if forward then U else reflectRegion movie 0 U := by
  by_cases h : forward = true
  · rw [if_pos h]
    calc
      _ = Finset.univ.biUnion (fun p => (T.box p).finsetCells) :=
        Finset.biUnion_congr rfl fun p _ => by rw [T.orientedParkingClip_region p, if_pos h]
      _ = U := T.cover
  · rw [if_neg h]
    calc
      _ = Finset.univ.biUnion (fun p => reflectRegion movie 0 (T.box p).finsetCells) :=
        Finset.biUnion_congr rfl fun p _ => by rw [T.orientedParkingClip_region p, if_neg h]
      _ = reflectRegion movie 0 (Finset.univ.biUnion fun p => (T.box p).finsetCells) :=
        (reflectRegion_biUnion movie 0 _ _).symm
      _ = reflectRegion movie 0 U := congrArg (reflectRegion movie 0) T.cover

namespace FixedRunParking.UnaryParkingConnectors

variable {ι κ : Type} {P : Finset (Box 4)} {M : ℕ+} {movie : Fin 4}
  {ambient : HalfOpenLatticeBox 3} {I : Finset ι} {source : ι → PeriodicMovieClip M movie}
  {J : Finset κ} {obstacle : κ → HalfOpenLatticeBox 3} {gap margin : ℕ} {start finish : ℤ}
  {R : FixedRunParking M movie ambient I source J obstacle gap margin}
  {C : LiteralMovieChronology start finish M} {hCount : C.count = I.card} {minWidth : ℕ}
  (D : UnaryParkingConnectors (P := P) R C hCount finish minWidth)

theorem prepend_reflectedParking_before_literal_emission {scale : ℕ}
    (A before after : ArrayBoundary P movie scale) (time : ℤ) (height : ℕ) (hTime : time = -start)
    (hM : ∀ R ∈ P, (R movie : ℕ) ∣ (M : ℕ))
    (hJoin : (A.reflectHeight C.height).PhaseMatched M before)
    (eventPhysical U : Finset (Site 4)) (parkPhysical : Finset (Site 3))
    (hSource : reflectRegion movie 0 (I.biUnion (fun p => (source p).movieCells)) = U)
    (hFace : ∀ p ∈ I, (source p).start + ((source p).width : ℤ) = start) :
    let streams := (Finset.univ.biUnion fun p : ↥I => (D.X p).cells) ∪
      (Finset.univ.biUnion fun p => (D.Y p).cells)
    let reserve := streams.filter fun u => start ≤ u movie ∧ u movie < finish
    PositiveArrayStage ambient.finsetCells before after (eventPhysical ∪ U) time height →
    PositiveArrayStage ambient.finsetCells A A (extrudedRegion movie start C.height parkPhysical ∪ reserve) start C.height →
    PositiveArrayStage ambient.finsetCells (A.reflectHeight C.height) (after.shiftHeight C.height)
      ((extrudedRegion movie (-finish) C.height parkPhysical ∪ eventPhysical) ∪
        reflectRegion movie 0 (streams.filter (fun u => u movie < finish)))
      (-finish) (C.height + height) := by
  intro streams reserve hEvent hPark
  have hCut : start + (C.height : ℤ) = finish := by
    have h := C.height_cast
    omega
  have hEnd : -finish + (C.height : ℤ) = time := by omega
  have hPhysical := reflectRegion_movie_extruded movie 0 start C.height parkPhysical
  rw [zero_sub, hCut] at hPhysical
  have hPark' := hPark.reflect 0
  rw [zero_sub, hCut, reflectRegion_union, hPhysical] at hPark'
  have hEvent' : PositiveArrayStage ambient.finsetCells before after (eventPhysical ∪ U)
      (-finish + (C.height : ℤ)) height := hEnd.symm ▸ hEvent
  have hPeriod : (M : ℕ) ∣ C.height :=
    Finset.dvd_sum (fun k hk => C.cell_width_dvd (Finset.mem_range.mp hk))
  have hWhole := hPark'.append hEvent' hM hPeriod hJoin
  have hRead : streams.filter (fun u => u movie < finish) =
      (I.biUnion fun p => (source p).movieCells) ∪ reserve := D.emission_and_interior_readback hFace
  have hRegion :
      (extrudedRegion movie (-finish) C.height parkPhysical ∪ reflectRegion movie 0 reserve) ∪
        (eventPhysical ∪ U) =
      (extrudedRegion movie (-finish) C.height parkPhysical ∪ eventPhysical) ∪
        reflectRegion movie 0 (streams.filter (fun u => u movie < finish)) := by
    rw [hRead, reflectRegion_union, hSource]
    ext u
    simp only [Finset.mem_union]
    tauto
  exact hRegion ▸ hWhole

end FixedRunParking.UnaryParkingConnectors
end ContinuousRectangleTilings
