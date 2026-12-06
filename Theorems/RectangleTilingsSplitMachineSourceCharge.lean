import Theorems.RectangleTilingsRealizedMachineJoin
import Theorems.RectangleTilingsProtectedFixedOutsideArrayMachine

/-! The split machine's actual two boundary matches account for the
entire original source inventory, including the already reserved run ports. -/

set_option autoImplicit false
set_option maxHeartbeats 2600000
noncomputable section

namespace ContinuousRectangleTilings.ScheduledMovieRealization

open ProjectedArray
open scoped Classical

variable {ι : Type} [DecidableEq ι] {P : Finset (Box 4)} {A : HalfOpenLatticeBox 4}
  {I : Finset ι} {B : ι → HalfOpenLatticeBox 4} {movie : Fin 4} {M : ℕ+}
  {kind : ι → DirectionalHoleKind movie}
  {bottom top H mid gap countBound maxWidth oldExpansion oldA oldK : ℕ}
  {S : ScheduledDirectionalMovie P A I B movie M kind bottom top (H + mid + H) gap countBound
    maxWidth oldExpansion oldA oldK}
  (W : ScheduledMovieRealization S)

theorem splitMachine_all_source_charge_zero {scale : ℕ} (hP : TwoAxisCondition P)
    (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)) (hBottom : (M : ℕ) ∣ bottom)
    (hH : (M : ℕ) ∣ H) (hMid : (M : ℕ) ∣ mid) (hPos : 0 < H)
    (hZero : finiteRegionCharge P (A.finsetCells \ W.rawPhysical) = 0)
    (leftOut rightIn : ArrayBoundary P movie scale) (leftPorts rightPorts : Finset (Site 4))
    (room : HalfOpenLatticeBox 3)
    (X : FixedOutsideSplitArrayMachine P M movie scale room leftOut rightIn S.time.lo H mid)
    (hRoom : ∀ j, room.lower j ≤ room.upper j) (hRoomPhase : ∀ j, (M : ℤ) ∣ room.upper j - room.lower j) :
    let base := (projectedLatticeBox A movie).finsetCells
    let slabL := extrudedRegion movie (A.lower movie) S.leftHeight base
    let slabR := extrudedRegion movie S.outsideStart S.rightHeight base
    PositiveArrayStage base (ArrayBoundary.empty P movie scale) leftOut
      ((W.wrappedPhysical ∩ slabL) ∪ leftPorts) (A.lower movie) S.leftHeight →
    PositiveArrayStage base rightIn (ArrayBoundary.empty P movie scale)
      ((W.wrappedPhysical ∩ slabR) ∪ rightPorts) S.outsideStart S.rightHeight →
    Disjoint (W.wrappedPhysical ∩ slabL) leftPorts →
    Disjoint (W.wrappedPhysical ∩ slabR) rightPorts →
    finiteRegionCharge P leftPorts + finiteRegionCharge P rightPorts + finiteRegionCharge P W.runChannels +
      finiteRegionCharge P (X.forward ∪ X.backward) = 0 := by
  intro base slabL slabR left right hLeft hRight
  have hWidth : 0 < H + mid + H := by omega
  have hPeriod : (M : ℕ) ∣ H + mid + H := dvd_add (dvd_add hH hMid) hH
  have hLeftPeriod := (S.outside_phase_data hBottom hPeriod).1
  have hm := fun R hR => hM R hR movie
  have hMachine := X.parts.positive hm hH hMid
  have hJoinLeft := X.input_join.join_charge_across_periodic_wait (wait := 0) (A.lower movie)
    hm hLeftPeriod (dvd_zero _) (fun p hp => (left.outputFits p hp).1)
  rw [Nat.add_zero, S.leftHeight_end] at hJoinLeft
  have hJoinRight := X.output_join.join_charge_across_periodic_wait (wait := 0) S.time.lo
    hm hPeriod (dvd_zero _) (fun p hp => (hMachine.outputFits p hp).1)
  rw [Nat.add_zero] at hJoinRight
  have hRawRoom := periodicMachineRoom_charge_zero hP M hM movie room S.time.lo (H + mid + H)
    hRoom hRoomPhase hPeriod
  exact W.sourceCharge_zero_of_outside_and_machine hm hPeriod hWidth hZero leftOut rightIn X.input X.output leftPorts rightPorts
    (X.forward ∪ X.backward) room.finsetCells S.time.lo (H + mid + H)
    left right hLeft hRight hMachine hRawRoom hJoinLeft hJoinRight

end ContinuousRectangleTilings.ScheduledMovieRealization

