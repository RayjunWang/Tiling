import Theorems.RectangleTilingsActualMachineWorldAssembly

/-! Close the original punctured region once the true outside, machine,
and collector partitions have been positively filled. -/

set_option autoImplicit false
set_option maxHeartbeats 4700000
noncomputable section

namespace ContinuousRectangleTilings.ScheduledMovieRealization
open ProjectedArray
open scoped Classical

theorem finish_literal_machine_world
    {ι τ : Type} [DecidableEq ι] {P : Finset (Box 4)} {A : HalfOpenLatticeBox 4}
    {I : Finset ι} {B : ι → HalfOpenLatticeBox 4} {movie : Fin 4} {M : ℕ+}
    {kind : ι → DirectionalHoleKind movie} {bottom top H middle gap countBound maxWidth expansion a K : ℕ}
    {S : ScheduledDirectionalMovie P A I B movie M kind bottom top (H + middle + H)
      gap countBound maxWidth expansion a K}
    (W : ScheduledMovieRealization S)
    {scale collar center : ℕ} {room : HalfOpenLatticeBox 3} {L R : ArrayBoundary P movie scale}
    (X : FixedOutsideSplitArrayMachine P M movie scale room L R S.time.lo H middle)
    (T : MachineRecodingTiming M S.time.lo H middle collar center)
    (hM : ∀ V ∈ P, (V movie : ℕ) ∣ (M : ℕ))
    (hBottom : (M : ℕ) ∣ bottom) (hH : (M : ℕ) ∣ H) (hMiddle : (M : ℕ) ∣ middle)
    (hLen : 0 < H + middle + H) (hRaw : ∀ p ∈ I, (B p).IsNestedIn A)
    (hZero : finiteRegionCharge P (A.finsetCells \ W.rawPhysical) = 0)
    (J : Finset τ) (channel owned : τ → Finset (Site 4))
    (hInside : ∀ p ∈ J, channel p ⊆ A.finsetCells)
    (hOwner : ∀ p ∈ J, channel p ∩ W.wrappedPhysical = owned p)
    (hCover : J.biUnion owned = W.runChannels)
    (hPair : (J : Set τ).PairwiseDisjoint channel)
    (hPositive : ∀ p ∈ J, FiniteRegionTiling P (channel p))
    (parkedL parkedR : Finset (Site 3)) :
    let base := (projectedLatticeBox A movie).finsetCells
    let phys := S.time.active.biUnion fun p => (projectedLatticeBox (B p) movie).finsetCells
    let U := X.parts.middleInput
    let free := base \ U.footprintSupport
    let streams := J.biUnion channel
    let world := W.wrappedPhysical ∪ streams
    let closeTime := S.time.lo + ((H + middle : ℕ) : ℤ)
    PositiveArrayStage base (ArrayBoundary.empty P movie scale) L
      (world ∩ extrudedRegion movie (A.lower movie) S.leftHeight base) (A.lower movie) S.leftHeight →
    PositiveArrayStage base R (ArrayBoundary.empty P movie scale)
      (world ∩ extrudedRegion movie S.outsideStart S.rightHeight base) S.outsideStart S.rightHeight →
    room.finsetCells ⊆ base → U.footprintSupport ⊆ base →
    Disjoint world (extrudedRegion movie (S.time.lo + (H : ℤ)) middle U.footprintSupport) →
    (∀ p ∈ U.carriers, U.height p + ArrayBoundary.incrementSelected (movie := movie) X.parts.updated p ≤ middle) →
    phys ∪ parkedL ⊆ base \ room.finsetCells → phys ∪ parkedR ⊆ base \ room.finsetCells →
    streams ∩ extrudedRegion movie S.time.lo H base = X.forward ∪ extrudedRegion movie S.time.lo H parkedL →
    streams ∩ extrudedRegion movie closeTime H base = X.backward ∪ extrudedRegion movie closeTime H parkedR →
    FiniteRegionTiling (deleteAxisPalette P movie) (base \ ((phys ∪ parkedL) ∪ room.finsetCells)) →
    FiniteRegionTiling (deleteAxisPalette P movie) (base \ ((phys ∪ parkedR) ∪ room.finsetCells)) →
    FiniteRegionTiling P (extrudedRegion movie T.left.lower T.left.width free \ world) →
    FiniteRegionTiling P (extrudedRegion movie T.left.upper center free \ world) →
    FiniteRegionTiling P (extrudedRegion movie T.right.lower T.right.width free \ world) →
    FiniteRegionTiling P (A.finsetCells \ W.rawPhysical) := by
  intro base phys U free streams world closeTime hLeft hRight hRoom hTrack hSafe hFit hKL hKR
    hSL hSR hEL hER hCL hCenter hCR
  have hMachine := W.positive_splitMachine_from_literal_residuals X T hM hH hMiddle hLen hRaw hZero
    streams parkedL parkedR hRoom hTrack hSafe hFit hKL hKR hSL hSR hEL hER hCL hCenter hCR
  exact W.finish_wholeSplitMachine hM hBottom hH hMiddle hRaw X J channel owned hInside hOwner hCover hPair
    hPositive hLeft hMachine hRight

end ContinuousRectangleTilings.ScheduledMovieRealization
