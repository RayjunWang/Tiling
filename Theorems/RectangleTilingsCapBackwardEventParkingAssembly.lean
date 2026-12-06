import Theorems.RectangleTilingsRealizedUpperCapCrossing
import Theorems.RectangleTilingsCapEventOriginalSourceJoin
import Theorems.RectangleTilingsThreeStageArrayMovie

/-! Assemble the actual backward event, its short stationary gap and
the actual upper-cap machine. The cap's complete straight prefix is
retained across the event, while the event ports keep their own face.
The genuine tagged unary parking stage then joins this exact reserve.
-/

set_option autoImplicit false
set_option maxHeartbeats 8500000
noncomputable section

namespace ContinuousRectangleTilings
open ProjectedArray
open scoped Classical

namespace ScheduledMovieRealization.UpperCapMachineOutput

variable {ι κ : Type} [DecidableEq ι] {P : Finset (Box 4)} {A : HalfOpenLatticeBox 4}
  {I : Finset ι} {B : ι → HalfOpenLatticeBox 4} {movie : Fin 4} {M : ℕ+}
  {kind : ι → DirectionalHoleKind movie} {bottom top length gap countBound maxWidth expansion a K : ℕ}
  {S : ScheduledDirectionalMovie P A I B movie M kind bottom top length gap countBound maxWidth expansion a K}
  {W : ScheduledMovieRealization S} {pad coarse capWidth : ℕ} {radius space : ℤ}
  {X : UpperCapCollars W pad coarse capWidth radius space} {Rcap : UpperCapRecodingWindow S}
  {regularGuard : ι → HalfOpenLatticeBox 3} {lookWidth lookReach : ℕ}
  {Y : UpperCapLookahead X Rcap regularGuard lookWidth lookReach}
  {scale aperture arrayBound portBound : ℕ} {guard : ℤ}
  {O : κ → HalfOpenLatticeBox 3} {obstacles : Finset κ}
  {rows cols width depth side margin arrayGap machineGap n : ℕ}
  {row : Fin n → Fin rows} {col : Fin n → Fin cols}
  (Z : UpperCapMachineOutput Y scale aperture arrayBound portBound guard
    O obstacles rows cols width depth side margin arrayGap machineGap n row col)

def capCrossingLanes : Finset (Site 3) := Finset.univ.biUnion fun p => (Z.ports.footprint p).finsetCells

def literalCapPhysical (_Z : UpperCapMachineOutput Y scale aperture arrayBound portBound guard
    O obstacles rows cols width depth side margin arrayGap machineGap n row col) : Finset (Site 4) := W.wrappedPhysical ∩
  extrudedRegion movie (A.upper movie - (top : ℤ)) top (projectedLatticeBox A movie).finsetCells

theorem lastBackwardEvent_timing (E : Finset (PhysicalMovieEvent ι)) (hE : E ∈ S.clusters)
    (hDirection : S.towardCollector E = false) (hWindow : Rcap.window = S.recodingInterval E) :
    Rcap.window.upper = (S.band E).lower ∧ (S.band E).width ≤ Rcap.crossing.width ∧
    (M : ℕ) ∣ (S.band E).width ∧ Rcap.window.upper + ((S.band E).width : ℤ) = (S.band E).upper := by
  have hFace : Rcap.window.upper = (S.band E).lower := by
    rw [hWindow]
    simp only [ScheduledDirectionalMovie.recodingInterval, hDirection, EventInterval.recodingWindow,
      Bool.false_eq_true, if_false]
  have hBand := (S.band E).width_cast
  have hCross := Rcap.crossing.width_cast
  change (Rcap.crossing.width : ℤ) = A.upper movie - (top : ℤ) - Rcap.window.upper at hCross
  have hBounds := (S.band_bounds E hE).2.2.1
  have hWidth : (S.band E).width ≤ Rcap.crossing.width := by
    apply Int.ofNat_le.mp
    omega
  have hPeriod : (M : ℕ) ∣ (S.band E).width := by
    apply Int.natCast_dvd_natCast.mp
    rw [(S.band E).width_cast]
    exact Int.modEq_iff_dvd.mp ((S.event_phases E hE).1.trans (S.event_phases E hE).2.symm)
  exact ⟨hFace, hWidth, hPeriod, by omega⟩

theorem join_backwardEvent_gap
    (hM : ∀ T ∈ P, (T movie : ℕ) ∣ (M : ℕ))
    {eventUpper eventBound : ℕ} {V : Finset (Site 4)}
    (_event : LiteralMoviePorts M movie Rcap.window.upper eventUpper eventBound false V)
    (eventHeight : ℕ) (hHeight : eventHeight ≤ Rcap.crossing.width) (hPeriod : (M : ℕ) ∣ eventHeight)
    (eventIn eventOut gapIn gapOut : ArrayBoundary P movie scale)
    (hEventPhase : eventOut.PhaseMatched M gapIn) (hCapPhase : gapOut.PhaseMatched M Z.array)
    (eventPhysical gapPhysical : Finset (Site 4))
    (hEvent : PositiveArrayStage (projectedLatticeBox A movie).finsetCells eventIn eventOut
      (eventPhysical ∪ (V ∪ extrudedRegion movie Rcap.window.upper eventHeight Z.capCrossingLanes))
      Rcap.window.upper eventHeight)
    (hGap : PositiveArrayStage (projectedLatticeBox A movie).finsetCells gapIn gapOut
      (gapPhysical ∪ extrudedRegion movie (Rcap.window.upper + (eventHeight : ℤ))
        (Rcap.crossing.width - eventHeight) Z.capCrossingLanes)
      (Rcap.window.upper + (eventHeight : ℤ)) (Rcap.crossing.width - eventHeight)) :
    PositiveArrayStage (projectedLatticeBox A movie).finsetCells eventIn (ArrayBoundary.empty P movie scale)
      (((eventPhysical ∪ gapPhysical) ∪ Z.literalCapPhysical) ∪
        ((Z.channels ∪ V) ∪ extrudedRegion movie Rcap.window.upper Rcap.crossing.width Z.capCrossingLanes))
      Rcap.window.upper (Rcap.crossing.width + top) := by
  have hParts : eventHeight + (Rcap.crossing.width - eventHeight) = Rcap.crossing.width := Nat.add_sub_of_le hHeight
  have hCut : (Rcap.window.upper + (eventHeight : ℤ)) + ((Rcap.crossing.width - eventHeight : ℕ) : ℤ) =
      A.upper movie - (top : ℤ) := by
    have hW := Rcap.crossing.width_cast
    change (Rcap.crossing.width : ℤ) = A.upper movie - (top : ℤ) - Rcap.window.upper at hW
    have hP := congrArg (fun k : ℕ => (k : ℤ)) hParts
    push_cast at hP
    omega
  have hCap : PositiveArrayStage (projectedLatticeBox A movie).finsetCells Z.array (ArrayBoundary.empty P movie scale)
      (Z.literalCapPhysical ∪ Z.channels)
      ((Rcap.window.upper + (eventHeight : ℤ)) + ((Rcap.crossing.width - eventHeight : ℕ) : ℤ)) top :=
    hCut.symm ▸ Z.stage
  have hGapPeriod : (M : ℕ) ∣ Rcap.crossing.width - eventHeight := Nat.dvd_sub Rcap.crossing_width_dvd hPeriod
  have hTail := hGap.appendFinal hCap hM hGapPeriod hCapPhase
  have hWhole := hEvent.appendFinal hTail hM hPeriod hEventPhase
  have hPrefix := (extrudedRegion_append movie Z.capCrossingLanes Rcap.window.upper eventHeight
    (Rcap.crossing.width - eventHeight)).2
  rw [hParts] at hPrefix
  have hReserve :
      (eventPhysical ∪ (V ∪ extrudedRegion movie Rcap.window.upper eventHeight Z.capCrossingLanes)) ∪
        ((gapPhysical ∪ extrudedRegion movie (Rcap.window.upper + (eventHeight : ℤ))
          (Rcap.crossing.width - eventHeight) Z.capCrossingLanes) ∪ (Z.literalCapPhysical ∪ Z.channels)) =
      (((eventPhysical ∪ gapPhysical) ∪ Z.literalCapPhysical) ∪
        ((Z.channels ∪ V) ∪ extrudedRegion movie Rcap.window.upper Rcap.crossing.width Z.capCrossingLanes)) := by
    rw [← hPrefix]
    ext u
    simp only [Finset.mem_union]
    tauto
  rw [hReserve] at hWhole
  have hTotal : eventHeight + (Rcap.crossing.width - eventHeight + top) = Rcap.crossing.width + top := by omega
  exact hTotal ▸ hWhole

theorem prepend_actualParking_to_backwardEvent_cap
    {ζ : Type} {eventUpper eventBound : ℕ} {V : Finset (Site 4)}
    (event : LiteralMoviePorts M movie Rcap.window.upper eventUpper eventBound false V)
    {registry : Finset ζ} {obstacle : ζ → HalfOpenLatticeBox 3} {parkGap parkMargin minWidth : ℕ}
    {start finish : ℤ}
    {parking : FixedRunParking M movie (projectedLatticeBox A movie) (backwardCapEventKeys Z.ports event)
      (backwardCapEventSource Z.ports event) registry obstacle parkGap parkMargin}
    {C : LiteralMovieChronology start finish M} {hCount : C.count = (backwardCapEventKeys Z.ports event).card}
    (D : FixedRunParking.UnaryParkingConnectors (P := P) parking C hCount finish minWidth)
    (hStart : start = -Rcap.window.upper)
    (hM : ∀ T ∈ P, (T movie : ℕ) ∣ (M : ℕ))
    (eventHeight : ℕ) (hHeight : eventHeight ≤ Rcap.crossing.width) (hPeriod : (M : ℕ) ∣ eventHeight)
    (eventIn eventOut gapIn gapOut held : ArrayBoundary P movie scale)
    (hEventPhase : eventOut.PhaseMatched M gapIn) (hCapPhase : gapOut.PhaseMatched M Z.array)
    (hParkPhase : (held.reflectHeight C.height).PhaseMatched M eventIn)
    (eventPhysical gapPhysical : Finset (Site 4)) (parkPhysical : Finset (Site 3)) :
    let streams := (Finset.univ.biUnion fun p => (D.X p).cells) ∪ (Finset.univ.biUnion fun p => (D.Y p).cells)
    let reserve := streams.filter fun u => start ≤ u movie ∧ u movie < finish
    PositiveArrayStage (projectedLatticeBox A movie).finsetCells eventIn eventOut
      (eventPhysical ∪ (V ∪ extrudedRegion movie Rcap.window.upper eventHeight Z.capCrossingLanes))
      Rcap.window.upper eventHeight →
    PositiveArrayStage (projectedLatticeBox A movie).finsetCells gapIn gapOut
      (gapPhysical ∪ extrudedRegion movie (Rcap.window.upper + (eventHeight : ℤ))
        (Rcap.crossing.width - eventHeight) Z.capCrossingLanes)
      (Rcap.window.upper + (eventHeight : ℤ)) (Rcap.crossing.width - eventHeight) →
    PositiveArrayStage (projectedLatticeBox A movie).finsetCells held held
      (extrudedRegion movie start C.height parkPhysical ∪ reserve) start C.height →
    PositiveArrayStage (projectedLatticeBox A movie).finsetCells (held.reflectHeight C.height) (ArrayBoundary.empty P movie scale)
      ((extrudedRegion movie (-finish) C.height parkPhysical ∪ ((eventPhysical ∪ gapPhysical) ∪ Z.literalCapPhysical)) ∪
        reflectRegion movie 0 (streams.filter fun u => u movie < finish))
      (-finish) (C.height + (Rcap.crossing.width + top)) := by
  intro streams reserve hEvent hGap hPark
  have hOutside := Z.join_backwardEvent_gap hM event eventHeight hHeight hPeriod eventIn eventOut gapIn gapOut
    hEventPhase hCapPhase eventPhysical gapPhysical hEvent hGap
  have hRead := D.originalCapEvent_crossing_readback hStart Rcap.inside.2
  change reflectRegion movie 0 (streams.filter fun u => u movie < start) =
    (Z.channels ∪ V) ∪ extrudedRegion movie Rcap.window.upper
      (A.upper movie - (top : ℤ) - Rcap.window.upper).toNat Z.capCrossingLanes at hRead
  have hCross : (A.upper movie - (top : ℤ) - Rcap.window.upper).toNat = Rcap.crossing.width := by
    have hw := Rcap.crossing.width_cast
    change (Rcap.crossing.width : ℤ) = A.upper movie - (top : ℤ) - Rcap.window.upper at hw
    rw [← hw]
    exact Int.toNat_natCast _
  rw [hCross] at hRead
  rw [← hRead] at hOutside
  have hWhole := D.prepend_reflectedParking_before_original_crossing
    eventIn (ArrayBoundary.empty P movie scale) held Rcap.window.upper (Rcap.crossing.width + top)
    (by omega) hM hParkPhase ((eventPhysical ∪ gapPhysical) ∪ Z.literalCapPhysical) parkPhysical hOutside hPark
  apply hWhole.emptyOutput_of_fullHeight
  intro p hp
  exact (Finset.notMem_empty p hp).elim

end ScheduledMovieRealization.UpperCapMachineOutput
end ContinuousRectangleTilings
