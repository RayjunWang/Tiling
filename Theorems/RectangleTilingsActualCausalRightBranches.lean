import Theorems.RectangleTilingsActualCausalBackwardBootstrap
import Theorems.RectangleTilingsAttachedCapParkedPrefix
import Theorems.RectangleTilingsStandaloneCapLiteralPrefix
import Theorems.RectangleTilingsTimedCapCollectorReadback
import Theorems.RectangleTilingsOrdinaryEventParkingChronology

/-! Attach the genuine standalone or mixed cap prefix to its actual
inward causal suffix and read the single retimed right outside world. -/

set_option autoImplicit false
set_option maxHeartbeats 14000000
noncomputable section

namespace ContinuousRectangleTilings.ScheduledMovieRealization.UpperCapMachineOutput

open ProjectedArray OutsideCellBatch
open scoped Classical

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

theorem wholeBackward_from_actualStandaloneCap
    (F : S.BackwardEventChronology)
    {ζ : Type} {J : Finset ζ} {obstacle : ζ → HalfOpenLatticeBox 3} {parkingGap parkingMargin minWidth : ℕ}
    (R : FixedRunParking M movie (projectedLatticeBox A movie) (Finset.univ : Finset (Fin Z.ports.count))
      Z.ports.orientedParkingClip J obstacle parkingGap parkingMargin)
    (C : LiteralMovieChronology (-Rcap.window.upper) (-Rcap.window.lower) M)
    (hCount : C.count = (Finset.univ : Finset (Fin Z.ports.count)).card)
    (D : R.UnaryParkingConnectors (P := P) C hCount (-Rcap.window.lower) minWidth)
    (hFace : Rcap.window.upper = A.upper movie - (top : ℤ)) (hLeft : S.finalOutsideCut ≤ Rcap.window.lower)
    (hWidth : 0 < minWidth) (hHeight : 0 < C.height)
    (hM : ∀ V ∈ P, (V movie : ℕ) ∣ (M : ℕ)) (hNest : ∀ p ∈ I, (B p).IsNestedIn A)
    (capArrivals : ↥(Finset.univ : Finset (Fin Z.ports.count)) → StraightMovieBridge M movie)
    (hCapOut : ∀ p, (capArrivals p).outgoing = (D.Y p).outgoing)
    (hCapArrival : ∀ p, -S.outsideStart ≤ (capArrivals p).arrival)
    (hCapOld : ((Finset.univ.biUnion fun p => (capArrivals p).cells).filter fun u => u movie < -Rcap.window.lower) =
      ((Finset.univ.biUnion fun p => (D.Y p).cells).filter fun u => u movie < -Rcap.window.lower))
    (T : ∀ k : Fin F.timeline.count, OutsideCellBatch F.timeline movie (projectedLatticeBox A movie).finsetCells k)
    (state : ℕ → ArrayBoundary P movie scale) (hInitial : state 0 = Z.array.waitingDual M)
    (tailArrivals : Key T → StraightMovieBridge M movie)
    (hTailOut : ∀ p, (tailArrivals p).outgoing = (parkedAt T p).outgoing)
    (hTailArrival : ∀ p, -S.outsideStart ≤ (tailArrivals p).arrival) :
    let base := (projectedLatticeBox A movie).finsetCells
    let capWorld := Finset.univ.biUnion fun p => (D.X p).cells ∪ (capArrivals p).cells
    let physical := reflectRegion movie 0 W.wrappedPhysical ∪ capWorld
    let XR := Sum.elim (fun p => (D.X p).reflect 0) (fun p => (originalAt T p).reflect 0)
    let YR := Sum.elim (fun p => (capArrivals p).reflect 0) (fun p => (tailArrivals p).reflect 0)
    let streams := Finset.univ.biUnion fun p => (XR p).cells ∪ (YR p).cells
    reflectRegion movie 0 capWorld ⊆ A.finsetCells →
    PositiveArrayStage base (Z.array.waitingDual M) (Z.array.waitingDual M)
      (extrudedRegion movie (-Rcap.window.upper) C.height S.finalPhysicalBase ∪
        D.literalBridgeCells.filter (fun u => -Rcap.window.upper ≤ u movie ∧ u movie < -Rcap.window.lower))
      (-Rcap.window.upper) C.height →
    (∀ k : Fin F.timeline.count, CellPositive physical (priorFootprint T k.val) (T k) (state k.val) (state (k.val + 1))) →
    ∃ input : ArrayBoundary P movie scale, input.PhaseMatched M ((state F.timeline.count).waitingDual M) ∧
      PositiveArrayStage base input (ArrayBoundary.empty P movie scale)
        ((W.wrappedPhysical ∪ streams) ∩ extrudedRegion movie S.outsideStart S.rightHeight base)
        S.outsideStart S.rightHeight := by
  intro base capWorld physical XR YR streams hInside hPark hCells
  obtain ⟨hQ, hOld, hWorld⟩ := D.timedCapCollector_reflectedRows capArrivals hCapOut hCapOld
  simp only [neg_neg] at hQ hOld
  let Q := fun p => (capArrivals p).reflect 0
  have hCut (p) : (Q p).cut ≤ S.finalOutsideCut := by
    have ha := hCapArrival p
    have he := S.collector_le_finalOutsideCut
    change S.time.lo + (length : ℤ) ≤ S.finalOutsideCut at he
    change -S.outsideStart ≤ (capArrivals p).arrival at ha
    unfold ScheduledDirectionalMovie.outsideStart at ha
    change 0 - ((capArrivals p).arrival + ((capArrivals p).arrivalWidth : ℤ)) +
      ((capArrivals p).arrivalWidth : ℤ) ≤ S.finalOutsideCut
    omega
  have hInA := hInside
  rw [hWorld] at hInA
  obtain ⟨capInput, hCapInput, hCap⟩ := Z.actualCapPrefix_from_standalone_bank_bridges R C hCount D
    hFace hLeft hWidth hHeight hM hNest Q hCut (fun p => (hQ p).1) (fun p => (hQ p).2) hOld hInA hPark
  have hPhase : capInput.PhaseMatched M ((state 0).waitingDual M) := by
    rw [hInitial]
    exact ArrayBoundary.phaseMatched_trans hCapInput
      (ArrayBoundary.phaseMatched_symm (Z.array.waitingDual_twice_phase M))
  have hEnd : S.finalOutsideCut + ((S.finalOutsideWidth + top : ℕ) : ℤ) = A.upper movie := by
    rw [Nat.cast_add, S.finalOutsideWidth_cast]
    ring
  rw [← hWorld] at hCap
  have hKeys : (Finset.univ : Finset ↥(Finset.univ : Finset (Fin Z.ports.count))).disjSum
      (Finset.univ : Finset (Key T)) = Finset.univ := by
    ext p
    cases p <;> simp
  simpa only [hKeys] using W.wholeBackward_from_actualUpperPrefix F.timeline rfl T state Finset.univ
    D.X capArrivals tailArrivals hTailOut hTailArrival hM capInput (S.finalOutsideWidth + top)
    hPhase hEnd hCells hCap

theorem wholeBackward_from_actualAttachedCap
    (F : S.BackwardEventChronology) (hLength : 0 < length)
    (c : Finset (PhysicalMovieEvent ι)) (hc : c ∈ S.clusters) (hDir : S.towardCollector c = false)
    (hWindow : Rcap.window = S.recodingInterval c)
    (hLast : ∀ d ∈ S.clusters, d ≠ c → (S.band d).upper < (S.band c).lower)
    (hTop : 0 < top) (hNest : ∀ p ∈ I, (B p).IsNestedIn A)
    (hM : ∀ V ∈ P, (V movie : ℕ) ∣ (M : ℕ))
    {ζ : Type} {eventUpper eventBound : ℕ} {V : Finset (Site 4)}
    (event : LiteralMoviePorts M movie Rcap.window.upper eventUpper eventBound false V)
    {registry : Finset ζ} {obstacle : ζ → HalfOpenLatticeBox 3} {parkingGap parkingMargin minWidth : ℕ}
    (R : FixedRunParking M movie (projectedLatticeBox A movie) (backwardCapEventKeys Z.ports event)
      (backwardCapEventSource Z.ports event) registry obstacle parkingGap parkingMargin)
    (C : LiteralMovieChronology (-Rcap.window.upper) (-Rcap.window.lower) M)
    (hCount : C.count = (backwardCapEventKeys Z.ports event).card)
    (D : R.UnaryParkingConnectors (P := P) C hCount (-Rcap.window.lower) minWidth)
    (hWidth : 0 < minWidth) (hHeight : 0 < C.height)
    (eventIn eventOut : ArrayBoundary P movie scale) (hExit : eventOut.PhaseMatched M Z.array)
    (parkPhysical : Finset (Site 3))
    (capArrivals : ↥(backwardCapEventKeys Z.ports event) → StraightMovieBridge M movie)
    (hCapOut : ∀ p, (capArrivals p).outgoing = (D.Y p).outgoing)
    (hCapArrival : ∀ p, -S.outsideStart ≤ (capArrivals p).arrival)
    (hCapOld : ((Finset.univ.biUnion fun p => (capArrivals p).cells).filter fun u => u movie < -Rcap.window.lower) =
      ((Finset.univ.biUnion fun p => (D.Y p).cells).filter fun u => u movie < -Rcap.window.lower))
    (hDrop : 1 ≤ F.timeline.count)
    (T : ∀ k : Fin (F.timeline.drop 1 hDrop).count,
      OutsideCellBatch (F.timeline.drop 1 hDrop) movie (projectedLatticeBox A movie).finsetCells k)
    (state : ℕ → ArrayBoundary P movie scale) (hInitial : state 0 = eventIn.waitingDual M)
    (tailArrivals : Key T → StraightMovieBridge M movie)
    (hTailOut : ∀ p, (tailArrivals p).outgoing = (parkedAt T p).outgoing)
    (hTailArrival : ∀ p, -S.outsideStart ≤ (tailArrivals p).arrival) :
    let base := (projectedLatticeBox A movie).finsetCells
    let capWorld := Finset.univ.biUnion fun p => (D.X p).cells ∪ (capArrivals p).cells
    let physical := reflectRegion movie 0 W.wrappedPhysical ∪ capWorld
    let XR := Sum.elim (fun p => (D.X p).reflect 0) (fun p => (originalAt T p).reflect 0)
    let YR := Sum.elim (fun p => (capArrivals p).reflect 0) (fun p => (tailArrivals p).reflect 0)
    let streams := Finset.univ.biUnion fun p => (XR p).cells ∪ (YR p).cells
    reflectRegion movie 0 capWorld ⊆ A.finsetCells →
    extrudedRegion movie Rcap.window.lower C.height parkPhysical =
      W.wrappedPhysical ∩ extrudedRegion movie Rcap.window.lower C.height base →
    PositiveArrayStage base eventIn eventOut
      ((W.wrappedPhysical ∩ extrudedRegion movie Rcap.window.upper (S.band c).width base) ∪
        (V ∪ extrudedRegion movie Rcap.window.upper (S.band c).width Z.capCrossingLanes))
      Rcap.window.upper (S.band c).width →
    PositiveArrayStage base (eventIn.waitingDual M) (eventIn.waitingDual M)
      (extrudedRegion movie (-Rcap.window.upper) C.height parkPhysical ∪
        D.literalBridgeCells.filter (fun u => -Rcap.window.upper ≤ u movie ∧ u movie < -Rcap.window.lower))
      (-Rcap.window.upper) C.height →
    (∀ k : Fin (F.timeline.drop 1 hDrop).count,
      CellPositive physical (priorFootprint T k.val) (T k) (state k.val) (state (k.val + 1))) →
    ∃ input : ArrayBoundary P movie scale,
      input.PhaseMatched M ((state (F.timeline.drop 1 hDrop).count).waitingDual M) ∧
      PositiveArrayStage base input (ArrayBoundary.empty P movie scale)
        ((W.wrappedPhysical ∪ streams) ∩ extrudedRegion movie S.outsideStart S.rightHeight base)
        S.outsideStart S.rightHeight := by
  intro base capWorld physical XR YR streams hInside hNative hEvent hPark hCells
  obtain ⟨hQ, hOld, hWorld⟩ := D.timedCapCollector_reflectedRows capArrivals hCapOut hCapOld
  simp only [neg_neg] at hQ hOld
  let Q := fun p => (capArrivals p).reflect 0
  have hCut (p) : (Q p).cut ≤ Rcap.window.lower := by
    have ha := hCapArrival p
    have he := Rcap.after_collector
    unfold ScheduledDirectionalMovie.outsideStart at ha
    change 0 - ((capArrivals p).arrival + ((capArrivals p).arrivalWidth : ℤ)) +
      ((capArrivals p).arrivalWidth : ℤ) ≤ Rcap.window.lower
    omega
  have hInA := hInside
  rw [hWorld] at hInA
  obtain ⟨hClock, _, hHeldPhase, hCap, _, _, _⟩ := Z.attachedCapPrefix_from_mixed_parking F hLength c hc hDir
    hWindow hLast hTop hNest hM event R C hCount D hWidth hHeight eventIn eventOut hExit parkPhysical
    Q hCut (fun p => (hQ p).1) (fun p => (hQ p).2) hOld hInA hNative hEvent hPark
  have hPhase : ((eventIn.waitingDual M).reflectHeight C.height).PhaseMatched M ((state 0).waitingDual M) := by
    rw [hInitial]
    exact ArrayBoundary.phaseMatched_trans hHeldPhase
      (ArrayBoundary.phaseMatched_symm (eventIn.waitingDual_twice_phase M))
  have hEnd : Rcap.window.lower + ((C.height + (Rcap.crossing.width + top) : ℕ) : ℤ) = A.upper movie := by
    have hW := C.height_cast
    have hw := Rcap.crossing.width_cast
    change (Rcap.crossing.width : ℤ) = A.upper movie - (top : ℤ) - Rcap.window.upper at hw
    push_cast
    omega
  rw [← hWorld] at hCap
  have hKeys : (Finset.univ : Finset ↥(backwardCapEventKeys Z.ports event)).disjSum
      (Finset.univ : Finset (Key T)) = Finset.univ := by
    ext p
    cases p <;> simp
  simpa only [hKeys] using W.wholeBackward_from_actualUpperPrefix (F.timeline.drop 1 hDrop) hClock
    T state Finset.univ D.X capArrivals tailArrivals hTailOut hTailArrival hM
    ((eventIn.waitingDual M).reflectHeight C.height) (C.height + (Rcap.crossing.width + top))
    hPhase hEnd hCells hCap

end ContinuousRectangleTilings.ScheduledMovieRealization.UpperCapMachineOutput
