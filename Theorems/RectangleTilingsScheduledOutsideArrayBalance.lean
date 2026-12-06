import Theorems.RectangleTilingsScheduledRunArrayCharge
import Theorems.RectangleTilingsLiteralOutsideArrayWord

/-! The exact two outside stages determine the central array charge
comparison even while the complete run reserves are still omitted. -/

set_option autoImplicit false
set_option maxHeartbeats 4300000

namespace ContinuousRectangleTilings.ScheduledDirectionalMovie

open ProjectedArray

variable {ι : Type} [DecidableEq ι] {P : Finset (Box 4)} {A : HalfOpenLatticeBox 4}
  {I : Finset ι} {B : ι → HalfOpenLatticeBox 4} {movie : Fin 4} {M : ℕ+}
  {kind : ι → DirectionalHoleKind movie}
  {bottom top length gap countBound maxWidth expansion a K : ℕ}
  (S : ScheduledDirectionalMovie P A I B movie M kind bottom top length gap countBound maxWidth expansion a K)

def leftHeight : ℕ := (S.time.lo - A.lower movie).toNat

def rightHeight : ℕ := (A.upper movie - (S.time.lo + (length : ℤ))).toNat

def outsideStart : ℤ := S.time.lo + (length : ℤ)

theorem leftHeight_end : A.lower movie + (S.leftHeight : ℤ) = S.time.lo := by
  have h := S.time.within.1
  unfold leftHeight
  rw [Int.toNat_of_nonneg (by omega)]
  omega

theorem rightHeight_end : S.outsideStart + (S.rightHeight : ℤ) = A.upper movie := by
  have h := S.time.within.2
  unfold outsideStart rightHeight
  rw [Int.toNat_of_nonneg (by omega)]
  omega

theorem outside_phase_data (hBottom : (M : ℕ) ∣ bottom) (hLength : (M : ℕ) ∣ length) :
    (M : ℕ) ∣ S.leftHeight ∧ S.outsideStart ≡ A.lower movie [ZMOD (M : ℤ)] := by
  have hBound : A.lower movie ≤ S.time.lo := by have h := S.time.within.1; omega
  obtain ⟨h, hStart, _⟩ := literalFreeInterval_phase_data M (A.lower movie) S.time.lo bottom length hBottom
    hLength S.time.lower_phase hBound
  exact ⟨h, hStart⟩

theorem outsideArrays_mappedChargeEq_of_wrapped {scale : ℕ}
    (wrapped : Finset (Site 4))
    (hWrapped : ∀ (start : ℤ) (height : ℕ),
      let slab := extrudedRegion movie start height (projectedLatticeBox A movie).finsetCells
      regionChargeToArrayLaurent P M movie (finiteRegionCharge P (slab \ (wrapped ∩ slab))) =
        regionChargeToArrayLaurent P M movie (finiteRegionCharge P (slab \ (S.rawPhysical ∩ slab))))
    (hM : ∀ R ∈ P, (R movie : ℕ) ∣ (M : ℕ))
    (hBottom : (M : ℕ) ∣ bottom) (hLengthPos : 0 < length) (hLength : (M : ℕ) ∣ length)
    (hZero : finiteRegionCharge P (A.finsetCells \ S.rawPhysical) = 0)
    (L R : ArrayBoundary P movie scale) (leftChannels rightChannels : Finset (Site 4)) :
    let base := (projectedLatticeBox A movie).finsetCells
    let leftSlab := extrudedRegion movie (A.lower movie) S.leftHeight base
    let rightSlab := extrudedRegion movie S.outsideStart S.rightHeight base
    PositiveArrayStage base (ArrayBoundary.empty P movie scale) L
      ((wrapped ∩ leftSlab) ∪ leftChannels) (A.lower movie) S.leftHeight →
    PositiveArrayStage base R (ArrayBoundary.empty P movie scale)
      ((wrapped ∩ rightSlab) ∪ rightChannels) S.outsideStart S.rightHeight →
    Disjoint (wrapped ∩ leftSlab) leftChannels →
    Disjoint (wrapped ∩ rightSlab) rightChannels →
    regionChargeToArrayLaurent P M movie (finiteRegionCharge P leftChannels) = 0 →
    regionChargeToArrayLaurent P M movie (finiteRegionCharge P rightChannels) = 0 →
    regionChargeToArrayLaurent P M movie (finiteRegionCharge P (L.below (A.lower movie))) =
      regionChargeToArrayLaurent P M movie (finiteRegionCharge P (R.below S.outsideStart)) := by
  intro base leftSlab rightSlab left right hDL hDR hCL hCR
  have hIn := S.time.within
  have hLo : A.lower movie ≤ S.time.lo := by omega
  have hHi : S.time.lo + (length : ℤ) ≤ A.upper movie := by omega
  have hRest := literalFreeInterval_outer_balance A I B movie S.time.lo length S.time.active S.time.active_subset
    hLengthPos ⟨hLo, hHi⟩ S.time.active_exact hZero (fun R hR => (hM R hR).trans hLength)
  change finiteRegionCharge P (leftSlab \ S.rawPhysical) +
    finiteRegionCharge P (rightSlab \ S.rawPhysical) = 0 at hRest
  have hp := S.outside_phase_data hBottom hLength
  have hL := left.mapped_punctured_charge M hDL hCL
  have hR := right.mapped_punctured_charge M hDR hCR
  have hEmpty1 : (ArrayBoundary.empty P movie scale).below (A.lower movie) = ∅ := by
    simp [ArrayBoundary.below, ArrayBoundary.empty, arrayInputPrefix]
  have hEmpty2 : (ArrayBoundary.empty P movie scale).above S.outsideStart S.rightHeight = ∅ := by
    simp [ArrayBoundary.above, ArrayBoundary.empty, arrayOutputTail]
  have hEmpty : finiteRegionCharge P ∅ = 0 := by simp [finiteRegionCharge]
  rw [hEmpty1, hEmpty, map_zero, zero_add, PositiveArrayStage.mapped_above_eq_neg_below M (A.lower movie)
    S.leftHeight hM hp.1 (fun p hp => (left.outputFits p hp).1)] at hL
  rw [hEmpty2, hEmpty, map_zero, add_zero] at hR
  have hBalance := congrArg (regionChargeToArrayLaurent P M movie) hRest
  rw [map_add, map_zero] at hBalance
  have clip (slab raw : Finset (Site 4)) : slab \ (raw ∩ slab) = slab \ raw := by
    ext u
    simp only [Finset.mem_sdiff, Finset.mem_inter]
    tauto
  rw [← clip leftSlab S.rawPhysical, ← clip rightSlab S.rawPhysical,
    ← hWrapped (A.lower movie) S.leftHeight,
    ← hWrapped S.outsideStart S.rightHeight, hL, hR] at hBalance
  exact neg_add_eq_zero.mp hBalance

theorem outsideArrays_mappedChargeEq {scale : ℕ}
    (hM : ∀ R ∈ P, (R movie : ℕ) ∣ (M : ℕ))
    (hBottom : (M : ℕ) ∣ bottom) (hLengthPos : 0 < length) (hLength : (M : ℕ) ∣ length)
    (hRaw : (I : Set ι).PairwiseDisjoint fun p => (B p).finsetCells)
    (hZero : finiteRegionCharge P (A.finsetCells \ S.rawPhysical) = 0)
    (L R : ArrayBoundary P movie scale) (leftChannels rightChannels : Finset (Site 4)) :
    let base := (projectedLatticeBox A movie).finsetCells
    let leftSlab := extrudedRegion movie (A.lower movie) S.leftHeight base
    let rightSlab := extrudedRegion movie S.outsideStart S.rightHeight base
    PositiveArrayStage base (ArrayBoundary.empty P movie scale) L
      ((S.wrappedPhysical ∩ leftSlab) ∪ leftChannels) (A.lower movie) S.leftHeight →
    PositiveArrayStage base R (ArrayBoundary.empty P movie scale)
      ((S.wrappedPhysical ∩ rightSlab) ∪ rightChannels) S.outsideStart S.rightHeight →
    Disjoint (S.wrappedPhysical ∩ leftSlab) leftChannels →
    Disjoint (S.wrappedPhysical ∩ rightSlab) rightChannels →
    regionChargeToArrayLaurent P M movie (finiteRegionCharge P leftChannels) = 0 →
    regionChargeToArrayLaurent P M movie (finiteRegionCharge P rightChannels) = 0 →
    regionChargeToArrayLaurent P M movie (finiteRegionCharge P (L.below (A.lower movie))) =
      regionChargeToArrayLaurent P M movie (finiteRegionCharge P (R.below S.outsideStart)) := by
  exact S.outsideArrays_mappedChargeEq_of_wrapped S.wrappedPhysical
    (S.mapped_puncturedWrapped_charge_eq hRaw) hM hBottom hLengthPos hLength hZero L R leftChannels rightChannels

end ContinuousRectangleTilings.ScheduledDirectionalMovie
