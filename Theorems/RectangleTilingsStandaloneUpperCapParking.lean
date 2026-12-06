import Theorems.RectangleTilingsNoClusterCapSourceCharge
import Theorems.RectangleTilingsBackwardEventUnaryParkingJoin
import Theorems.RectangleTilingsCapInventoryPhases
import Theorems.RectangleTilingsUnaryParkingWaitingSeed

/-! Join the actual isolated upper cap to its original unary parking collar. -/

set_option autoImplicit false
set_option maxHeartbeats 10200000
noncomputable section

namespace ContinuousRectangleTilings.ScheduledMovieRealization.UpperCapMachineOutput

open ProjectedArray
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

/-- The standalone upper collar starts at the actual cap face and uses
its original literal outgoing rectangles. The held array is the
canonical reflected phase of that same actual cap array. -/
theorem standalone_cap_with_actual_parking
    {ζ : Type} {J : Finset ζ} {obstacle : ζ → HalfOpenLatticeBox 3} {parkingGap parkingMargin minWidth : ℕ}
    (parking : FixedRunParking M movie (projectedLatticeBox A movie) (Finset.univ : Finset (Fin Z.ports.count))
      Z.ports.orientedParkingClip J obstacle parkingGap parkingMargin)
    (C : LiteralMovieChronology (-Rcap.window.upper) (-Rcap.window.lower) M)
    (hCount : C.count = (Finset.univ : Finset (Fin Z.ports.count)).card)
    (D : parking.UnaryParkingConnectors (P := P) C hCount (-Rcap.window.lower) minWidth)
    (none : S.clusters = ∅) (hM : ∀ V ∈ P, (V movie : ℕ) ∣ (M : ℕ))
    (physical : Finset (Site 3)) :
    let base := (projectedLatticeBox A movie).finsetCells
    let held := Z.array.waitingDual M
    let streams := (Finset.univ.biUnion fun p => (D.X p).cells) ∪ (Finset.univ.biUnion fun p => (D.Y p).cells)
    let reserve := streams.filter fun u => -Rcap.window.upper ≤ u movie ∧ u movie < -Rcap.window.lower
    let outgoing := held.reflectHeight C.height
    PositiveArrayStage base held held
      (extrudedRegion movie (-Rcap.window.upper) C.height physical ∪ reserve) (-Rcap.window.upper) C.height →
    outgoing.PhaseMatched M Z.array ∧
    PositiveArrayStage base outgoing (ArrayBoundary.empty P movie scale)
      ((extrudedRegion movie Rcap.window.lower C.height physical ∪ Z.literalCapPhysical) ∪
        reflectRegion movie 0 (streams.filter (fun u => u movie < -Rcap.window.lower)))
      Rcap.window.lower (C.height + top) := by
  intro base held streams reserve outgoing hPark
  have hPhase : held.PhaseMatched M (Z.array.waitingDual M) :=
    ⟨rfl, fun _ _ => Nat.ModEq.refl _⟩
  have hPeriod : (M : ℕ) ∣ C.height :=
    Finset.dvd_sum (fun k hk => C.cell_width_dvd (Finset.mem_range.mp hk))
  have hJoin := ArrayBoundary.phaseMatched_trans
    (hPhase.reflect_periodic_to_waitingDual M hPark.inputFits hPeriod) (Z.array.waitingDual_twice_phase M)
  have hFace := (Rcap.no_clusters_standalone none).1
  have hTime : A.upper movie - (top : ℤ) = -(-Rcap.window.upper) := by rw [neg_neg, hFace]
  have hSource :
      reflectRegion movie 0 ((Finset.univ : Finset (Fin Z.ports.count)).biUnion
        (fun p => (Z.ports.orientedParkingClip p).movieCells)) = Z.channels := by
    simp only [Z.ports.orientedParkingClip_familyCover, Bool.false_eq_true, if_false, reflectRegion_involutive]
  have hAt (p : Fin Z.ports.count) (_ : p ∈ (Finset.univ : Finset (Fin Z.ports.count))) :
      (Z.ports.orientedParkingClip p).start + ((Z.ports.orientedParkingClip p).width : ℤ) = -Rcap.window.upper := by
    simp only [Z.ports.orientedParkingClip_end p, Bool.false_eq_true, if_false, hFace]
  have hResult := D.prepend_reflectedParking_before_literal_emission held Z.array (ArrayBoundary.empty P movie scale)
    (A.upper movie - (top : ℤ)) top hTime hM hJoin Z.literalCapPhysical Z.channels physical hSource hAt Z.stage hPark
  have hEmpty : (ArrayBoundary.empty P movie scale).carriers = ∅ := rfl
  refine ⟨hJoin, ?_⟩
  rw [neg_neg] at hResult
  apply hResult.emptyOutput_of_fullHeight
  intro p hp
  exact (Finset.notMem_empty p (hEmpty ▸ hp)).elim

end ContinuousRectangleTilings.ScheduledMovieRealization.UpperCapMachineOutput
