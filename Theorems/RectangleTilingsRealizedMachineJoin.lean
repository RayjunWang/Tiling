import Theorems.RectangleTilingsRealizedMovieArrayCharge
import Theorems.RectangleTilingsRealizedMovieShellCharge
import Theorems.RectangleTilingsMachineInterfaceCharges

/-! Read off both the projected array equality and the original stream
balance from the actual oriented run realization. -/

set_option autoImplicit false
set_option maxHeartbeats 850000

namespace ContinuousRectangleTilings.ScheduledMovieRealization

open ProjectedArray

variable {ι : Type} [DecidableEq ι] {P : Finset (Box 4)} {A : HalfOpenLatticeBox 4}
  {I : Finset ι} {B : ι → HalfOpenLatticeBox 4} {movie : Fin 4} {M : ℕ+}
  {kind : ι → DirectionalHoleKind movie}
  {bottom top length gap countBound maxWidth oldExpansion oldA oldK : ℕ}
  {S : ScheduledDirectionalMovie P A I B movie M kind bottom top length gap countBound maxWidth oldExpansion oldA oldK}
  (W : ScheduledMovieRealization S)

theorem outsideArrays_mappedChargeEq {scale : ℕ}
    (hM : ∀ R ∈ P, (R movie : ℕ) ∣ (M : ℕ))
    (hBottom : (M : ℕ) ∣ bottom) (hLengthPos : 0 < length) (hLength : (M : ℕ) ∣ length)
    (hRaw : (I : Set ι).PairwiseDisjoint fun p => (B p).finsetCells)
    (hZero : finiteRegionCharge P (A.finsetCells \ W.rawPhysical) = 0)
    (leftOut rightIn : ArrayBoundary P movie scale) (leftPorts rightPorts : Finset (Site 4)) :
    let base := (projectedLatticeBox A movie).finsetCells
    let slabL := extrudedRegion movie (A.lower movie) S.leftHeight base
    let slabR := extrudedRegion movie S.outsideStart S.rightHeight base
    PositiveArrayStage base (ArrayBoundary.empty P movie scale) leftOut
      ((W.wrappedPhysical ∩ slabL) ∪ leftPorts) (A.lower movie) S.leftHeight →
    PositiveArrayStage base rightIn (ArrayBoundary.empty P movie scale)
      ((W.wrappedPhysical ∩ slabR) ∪ rightPorts) S.outsideStart S.rightHeight →
    Disjoint (W.wrappedPhysical ∩ slabL) leftPorts →
    Disjoint (W.wrappedPhysical ∩ slabR) rightPorts →
    regionChargeToArrayLaurent P M movie (finiteRegionCharge P leftPorts) = 0 →
    regionChargeToArrayLaurent P M movie (finiteRegionCharge P rightPorts) = 0 →
    regionChargeToArrayLaurent P M movie (finiteRegionCharge P (leftOut.below (A.lower movie))) =
      regionChargeToArrayLaurent P M movie (finiteRegionCharge P (rightIn.below S.outsideStart)) := by
  exact S.outsideArrays_mappedChargeEq_of_wrapped W.wrappedPhysical
    (W.mapped_puncturedWrapped_charge_eq hRaw) hM hBottom hLengthPos hLength hZero
    leftOut rightIn leftPorts rightPorts

theorem all_source_charge_zero {scale : ℕ} (hP : TwoAxisCondition P)
    (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)) (hBottom : (M : ℕ) ∣ bottom)
    (hLength : (M : ℕ) ∣ length) (hPos : 0 < length)
    (hZero : finiteRegionCharge P (A.finsetCells \ W.rawPhysical) = 0)
    (leftOut rightIn : ArrayBoundary P movie scale) (leftPorts rightPorts : Finset (Site 4))
    (room : HalfOpenLatticeBox 3) (middleStart : ℤ) (H upper exportBound beforeWait afterWait : ℕ)
    (X : FixedOutsideArrayMachine P M movie scale room leftOut rightIn middleStart H upper exportBound)
    (hRoom : ∀ j, room.lower j ≤ room.upper j) (hRoomPhase : ∀ j, (M : ℤ) ∣ room.upper j - room.lower j)
    (hH : (M : ℕ) ∣ H) (hbw : (M : ℕ) ∣ beforeWait) (haw : (M : ℕ) ∣ afterWait)
    (hStart : A.lower movie + ((S.leftHeight + beforeWait : ℕ) : ℤ) = middleStart)
    (hFinish : middleStart + (((H + H + H) + afterWait : ℕ) : ℤ) = S.outsideStart) :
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
  have hb := (S.outside_phase_data hBottom hLength).1
  have hm := fun R hR => hM R hR movie
  obtain ⟨joinLeft, joinRight⟩ :=
    X.interface_charges_zero S.leftHeight beforeWait afterWait (A.lower movie) S.outsideStart hm hb hH hbw haw
      hStart (fun p hp => (left.outputFits p hp).1) hFinish
  have hRawRoom :=
    periodicMachineRoom_charge_zero hP M hM movie room middleStart (H + H + H) hRoom hRoomPhase
      (dvd_add (dvd_add hH hH) hH)
  exact W.sourceCharge_zero_of_outside_and_machine hm hLength hPos hZero leftOut rightIn X.input X.output
    leftPorts rightPorts (X.forward ∪ X.backward) room.finsetCells middleStart (H + H + H)
    left right hLeft hRight X.positive hRawRoom joinLeft joinRight

end ContinuousRectangleTilings.ScheduledMovieRealization
