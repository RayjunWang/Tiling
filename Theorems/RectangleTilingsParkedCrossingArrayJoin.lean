import Theorems.RectangleTilingsCrossingUnaryParkingJoin

/-! Combine the real event, a straight cap crossing when present, and
the nearby parking collar while preserving the actual array phases. -/

set_option autoImplicit false
set_option maxHeartbeats 5100000
noncomputable section

namespace ContinuousRectangleTilings.FixedRunParking.UnaryParkingConnectors

open ContinuousRectangleTilings ProjectedArray
open scoped Classical

variable {ι κ : Type} {P : Finset (Box 4)} {M : ℕ+} {movie : Fin 4}
  {ambient : HalfOpenLatticeBox 3} {I : Finset ι} {source : ι → PeriodicMovieClip M movie}
  {J : Finset κ} {obstacle : κ → HalfOpenLatticeBox 3} {gap margin : ℕ} {start finish : ℤ}
  {R : FixedRunParking M movie ambient I source J obstacle gap margin}
  {C : LiteralMovieChronology start finish M} {hCount : C.count = I.card} {minWidth : ℕ}
  (D : UnaryParkingConnectors (P := P) R C hCount finish minWidth)

theorem append_after_original_crossing {scale : ℕ}
    (before after held : ArrayBoundary P movie scale) (time : ℤ) (height : ℕ)
    (hStart : start = time + (height : ℤ))
    (hM : ∀ R ∈ P, (R movie : ℕ) ∣ (M : ℕ)) (hPeriod : (M : ℕ) ∣ height)
    (hPhase : after.PhaseMatched M held) (eventPhysical : Finset (Site 4)) (parkPhysical : Finset (Site 3)) :
    let streams := (Finset.univ.biUnion fun p : ↥I => (D.X p).cells) ∪ (Finset.univ.biUnion fun p => (D.Y p).cells)
    let reserve := streams.filter fun u => start ≤ u movie ∧ u movie < finish
    PositiveArrayStage ambient.finsetCells before after
      (eventPhysical ∪ streams.filter (fun u => u movie < start)) time height →
    PositiveArrayStage ambient.finsetCells held held
      (extrudedRegion movie start C.height parkPhysical ∪ reserve) start C.height →
    PositiveArrayStage ambient.finsetCells before (held.shiftHeight height)
      ((eventPhysical ∪ extrudedRegion movie start C.height parkPhysical) ∪
        streams.filter (fun u => u movie < finish)) time (height + C.height) := by
  intro streams reserve hEvent hPark
  have hPark' : PositiveArrayStage ambient.finsetCells held held
      (extrudedRegion movie start C.height parkPhysical ∪ reserve) (time + (height : ℤ)) C.height := by
    exact (congrArg (fun t => PositiveArrayStage ambient.finsetCells held held
      (extrudedRegion movie start C.height parkPhysical ∪ reserve) t C.height) hStart).mp hPark
  have hWhole := hEvent.append hPark' hM hPeriod hPhase
  have hReads := D.original_faces_and_crossing_readback
  have hEq : streams.filter (fun u => u movie < finish) =
      streams.filter (fun u => u movie < start) ∪ reserve := hReads.1.symm ▸ hReads.2.1
  have hUnion : (eventPhysical ∪ streams.filter (fun u => u movie < start)) ∪
      (extrudedRegion movie start C.height parkPhysical ∪ reserve) =
      (eventPhysical ∪ extrudedRegion movie start C.height parkPhysical) ∪
        streams.filter (fun u => u movie < finish) := by
    rw [hEq]
    ext u
    simp only [Finset.mem_union]
    tauto
  exact hUnion ▸ hWhole

theorem prepend_reflectedParking_before_original_crossing {scale : ℕ}
    (before after held : ArrayBoundary P movie scale) (time : ℤ) (height : ℕ) (hTime : time = -start)
    (hM : ∀ R ∈ P, (R movie : ℕ) ∣ (M : ℕ))
    (hPhase : (held.reflectHeight C.height).PhaseMatched M before)
    (eventPhysical : Finset (Site 4)) (parkPhysical : Finset (Site 3)) :
    let streams := (Finset.univ.biUnion fun p : ↥I => (D.X p).cells) ∪ (Finset.univ.biUnion fun p => (D.Y p).cells)
    let reserve := streams.filter fun u => start ≤ u movie ∧ u movie < finish
    PositiveArrayStage ambient.finsetCells before after
      (eventPhysical ∪ reflectRegion movie 0 (streams.filter (fun u => u movie < start))) time height →
    PositiveArrayStage ambient.finsetCells held held
      (extrudedRegion movie start C.height parkPhysical ∪ reserve) start C.height →
    PositiveArrayStage ambient.finsetCells (held.reflectHeight C.height) (after.shiftHeight C.height)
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
  have hEvent' : PositiveArrayStage ambient.finsetCells before after
      (eventPhysical ∪ reflectRegion movie 0 (streams.filter (fun u => u movie < start)))
      (-finish + (C.height : ℤ)) height := hEnd.symm ▸ hEvent
  have hPeriod : (M : ℕ) ∣ C.height :=
    Finset.dvd_sum (fun k hk => C.cell_width_dvd (Finset.mem_range.mp hk))
  have hWhole := hPark'.append hEvent' hM hPeriod hPhase
  have hReads := D.original_faces_and_crossing_readback
  have hEq : streams.filter (fun u => u movie < finish) =
      streams.filter (fun u => u movie < start) ∪ reserve := hReads.1.symm ▸ hReads.2.1
  have hUnion :
      (extrudedRegion movie (-finish) C.height parkPhysical ∪ reflectRegion movie 0 reserve) ∪
        (eventPhysical ∪ reflectRegion movie 0 (streams.filter (fun u => u movie < start))) =
      (extrudedRegion movie (-finish) C.height parkPhysical ∪ eventPhysical) ∪
        reflectRegion movie 0 (streams.filter (fun u => u movie < finish)) := by
    rw [hEq, reflectRegion_union]
    ext u
    simp only [Finset.mem_union]
    tauto
  exact hUnion ▸ hWhole

end ContinuousRectangleTilings.FixedRunParking.UnaryParkingConnectors
