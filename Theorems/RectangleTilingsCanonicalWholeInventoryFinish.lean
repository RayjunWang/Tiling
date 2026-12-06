import Theorems.RectangleTilingsCanonicalHeldRoomSynchronization
import Theorems.RectangleTilingsWholeInventoryMovieFinish

/-! Synchronize the actual canonical outside arrays with the protected
fixed-end machine, and restore each literal whole channel exactly once.
Ownership is read from each original source key before taking its union;
there is no additional source crossing or independently supplied union
tiling in the conclusion.
-/

set_option autoImplicit false
set_option maxHeartbeats 8500000
noncomputable section

namespace ContinuousRectangleTilings.ScheduledMovieRealization
open ProjectedArray
open scoped Classical

variable {ι : Type} [DecidableEq ι] {P : Finset (Box 4)} {A : HalfOpenLatticeBox 4}
  {I : Finset ι} {B : ι → HalfOpenLatticeBox 4} {movie : Fin 4} {M : ℕ+}
  {kind : ι → DirectionalHoleKind movie} {bottom top length gap countBound maxWidth expansion a K : ℕ}
  {S : ScheduledDirectionalMovie P A I B movie M kind bottom top length gap countBound maxWidth expansion a K}
  (W : ScheduledMovieRealization S)

theorem outsideHeights_eq_of_actual_endpoints (leftHeight rightHeight : ℕ)
    (hLeft : A.lower movie + (leftHeight : ℤ) = S.time.lo)
    (hRight : S.time.lo + (length : ℤ) + (rightHeight : ℤ) = A.upper movie) :
    leftHeight = S.leftHeight ∧ rightHeight = S.rightHeight := by
  have hl := S.leftHeight_end
  have hr := S.rightHeight_end
  change S.time.lo + (length : ℤ) + (S.rightHeight : ℤ) = A.upper movie at hr
  constructor <;> omega

theorem wholeChannel_ownership_of_original_keys {τ : Type} (J : Finset τ)
    (channel owned : τ → Finset (Site 4))
    (hEach : ∀ p ∈ J, channel p ∩ W.wrappedPhysical = owned p)
    (hCover : J.biUnion owned = W.runChannels) :
    (J.biUnion channel) ∩ W.wrappedPhysical = W.runChannels := by
  rw [← hCover]
  ext u
  constructor
  · intro hu
    obtain ⟨hs, hw⟩ := Finset.mem_inter.mp hu
    obtain ⟨p, hp, hu⟩ := Finset.mem_biUnion.mp hs
    exact Finset.mem_biUnion.mpr ⟨p, hp, (hEach p hp) ▸ Finset.mem_inter.mpr ⟨hu, hw⟩⟩
  · intro hu
    obtain ⟨p, hp, hu⟩ := Finset.mem_biUnion.mp hu
    rw [← hEach p hp] at hu
    exact Finset.mem_inter.mpr
      ⟨Finset.mem_biUnion.mpr ⟨p, hp, (Finset.mem_inter.mp hu).1⟩, (Finset.mem_inter.mp hu).2⟩

theorem finish_synchronizedWholeChannelMovie {scale : ℕ}
    (hM : ∀ T ∈ P, (T movie : ℕ) ∣ (M : ℕ))
    (hBottom : (M : ℕ) ∣ bottom) (hLength : (M : ℕ) ∣ length)
    (hRaw : ∀ p ∈ I, (B p).IsNestedIn A)
    (canonicalLeft canonicalRight left right middleInput middleOutput : ArrayBoundary P movie scale)
    {machineRoom : HalfOpenLatticeBox 3} {machineStart : ℤ} {machineHeight upper exportBound : ℕ}
    (X : FixedOutsideArrayMachine P M movie scale machineRoom canonicalLeft canonicalRight
      machineStart machineHeight upper exportBound)
    (hLeftPhase : left.PhaseMatched M canonicalLeft) (hRightPhase : right.PhaseMatched M canonicalRight)
    (hMiddleInput : X.input.PhaseMatched M middleInput) (hMiddleOutput : middleOutput.PhaseMatched M X.output)
    {τ : Type} (J : Finset τ) (channel owned : τ → Finset (Site 4))
    (hInside : ∀ p ∈ J, channel p ⊆ A.finsetCells)
    (hEachOwner : ∀ p ∈ J, channel p ∩ W.wrappedPhysical = owned p)
    (hCoverOwners : J.biUnion owned = W.runChannels)
    (hPair : (J : Set τ).PairwiseDisjoint channel)
    (hPositive : ∀ p ∈ J, FiniteRegionTiling P (channel p)) :
    let streams := J.biUnion channel
    let base := (projectedLatticeBox A movie).finsetCells
    let slabLeft := extrudedRegion movie (A.lower movie) S.leftHeight base
    let slabMiddle := extrudedRegion movie S.time.lo length base
    let slabRight := extrudedRegion movie S.outsideStart S.rightHeight base
    PositiveArrayStage base (ArrayBoundary.empty P movie scale) left
      ((W.wrappedPhysical ∪ streams) ∩ slabLeft) (A.lower movie) S.leftHeight →
    PositiveArrayStage base middleInput middleOutput
      ((W.wrappedPhysical ∪ streams) ∩ slabMiddle) S.time.lo length →
    PositiveArrayStage base right (ArrayBoundary.empty P movie scale)
      ((W.wrappedPhysical ∪ streams) ∩ slabRight) S.outsideStart S.rightHeight →
    streams ∩ W.wrappedPhysical = W.runChannels ∧
      FiniteRegionTiling P streams ∧ FiniteRegionTiling P (A.finsetCells \ W.rawPhysical) := by
  intro streams base slabLeft slabMiddle slabRight hLeft hMiddle hRight
  have hOwners := W.wholeChannel_ownership_of_original_keys J channel owned hEachOwner hCoverOwners
  have hStreams : FiniteRegionTiling P streams := FiniteRegionTiling.biUnion J channel hPair hPositive
  obtain ⟨hJoinLeft, hJoinRight, _, _⟩ := X.synchronize_actualOuterBoundaries
    left right middleInput middleOutput hLeftPhase hRightPhase hMiddleInput hMiddleOutput
  refine ⟨hOwners, hStreams, ?_⟩
  exact W.finish_closedMovie_of_whole_channel_inventory hM hBottom hLength hRaw
    middleInput left right middleOutput streams (Finset.biUnion_subset.mpr hInside) hOwners
    hLeft hMiddle hRight hJoinLeft hJoinRight hStreams

end ContinuousRectangleTilings.ScheduledMovieRealization
