import Theorems.RectangleTilingsOrdinaryFreeOutsideDisjoint
import Theorems.RectangleTilingsRealizedMachineJoin

/-! The actual cap-only outside stages supply the exact machine charge. -/

set_option autoImplicit false
set_option maxHeartbeats 5600000
noncomputable section

namespace ContinuousRectangleTilings.ScheduledMovieRealization

open ProjectedArray
open scoped Classical

variable {ι κ : Type} [DecidableEq ι] {P : Finset (Box 4)} {A : HalfOpenLatticeBox 4}
  {I : Finset ι} {B : ι → HalfOpenLatticeBox 4} {movie : Fin 4} {M : ℕ+}
  {kind : ι → DirectionalHoleKind movie} {bottom top length gap countBound maxWidth expansion a K : ℕ}
  {S : ScheduledDirectionalMovie P A I B movie M kind bottom top length gap countBound maxWidth expansion a K}
  (W : ScheduledMovieRealization S)

theorem no_runChannels_of_no_clusters (none : S.clusters = ∅) : W.runChannels = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro x hx
  obtain ⟨r, _, _⟩ := Finset.mem_biUnion.mp hx
  have hr := List.mem_toFinset.mpr (S.assigned r)
  rw [S.order_cover, none] at hr
  exact Finset.notMem_empty _ hr

namespace UpperCapMachineOutput

variable {W} {pad coarse capWidth : ℕ} {radius space : ℤ}
  {X : UpperCapCollars W pad coarse capWidth radius space} {Rcap : UpperCapRecodingWindow S}
  {regularGuard : ι → HalfOpenLatticeBox 3} {lookWidth lookReach : ℕ}
  {Y : UpperCapLookahead X Rcap regularGuard lookWidth lookReach}
  {scale aperture arrayBound portBound : ℕ} {guard : ℤ}
  {O : κ → HalfOpenLatticeBox 3} {obstacles : Finset κ}
  {rows cols width depth side margin arrayGap machineGap n : ℕ}
  {row : Fin n → Fin rows} {col : Fin n → Fin cols}
  (Z : UpperCapMachineOutput Y scale aperture arrayBound portBound guard
    O obstacles rows cols width depth side margin arrayGap machineGap n row col)

/-- With no scheduled cluster, the original bottom cap and the actual
upper cap produce the whole outside pair. The exact input/output array
charge required by the central machine is a conclusion, even when the
upper cap emitted nonempty physical streams. -/
theorem outsideMachineInput_of_no_clusters
    (hNone : S.clusters = ∅) (hLength : 0 < length) (hPeriod : (M : ℕ) ∣ length)
    (hBottom : 0 < bottom) (hBottomPeriod : (M : ℕ) ∣ bottom) (hTop : 0 < top)
    (hGuard : 0 ≤ guard) (hSpace : 0 ≤ space)
    (hM : ∀ T ∈ P, (T movie : ℕ) ∣ (M : ℕ)) (hNest : ∀ p ∈ I, (B p).IsNestedIn A)
    (hRaw : (I : Set ι).PairwiseDisjoint fun p => (B p).finsetCells)
    (hZero : finiteRegionCharge P (A.finsetCells \ W.rawPhysical) = 0) :
    let base := (projectedLatticeBox A movie).finsetCells
    let L := ArrayBoundary.empty P movie scale
    let leftSlab := extrudedRegion movie (A.lower movie) S.leftHeight base
    let rightSlab := extrudedRegion movie S.outsideStart S.rightHeight base
    let rightPorts := Z.channels ∪ extrudedRegion movie S.outsideStart S.finalOutsideWidth Z.capCrossingLanes
    PositiveArrayStage base L L (W.wrappedPhysical ∩ extrudedRegion movie (A.lower movie) bottom base)
      (A.lower movie) bottom →
    ∃ R : ArrayBoundary P movie scale,
      R.PhaseMatched M Z.array ∧
      PositiveArrayStage base L L ((W.wrappedPhysical ∩ leftSlab) ∪ ∅) (A.lower movie) S.leftHeight ∧
      PositiveArrayStage base R L ((W.wrappedPhysical ∩ rightSlab) ∪ rightPorts) S.outsideStart S.rightHeight ∧
      Disjoint (W.wrappedPhysical ∩ rightSlab) rightPorts ∧
      regionChargeToArrayLaurent P M movie (finiteRegionCharge P rightPorts) = 0 ∧
      regionChargeToArrayLaurent P M movie (finiteRegionCharge P (R.below S.outsideStart)) = 0 ∧
      W.runChannels = ∅ := by
  intro base L leftSlab rightSlab rightPorts hCap
  have hLeft : ∀ c ∈ S.clusters, S.towardCollector c ≠ true := by
    intro c hc
    exact (Finset.notMem_empty c (hNone ▸ hc)).elim
  have hRight : S.backwardEvents = ∅ := by simp [ScheduledDirectionalMovie.backwardEvents, hNone]
  have left := W.wholeOutside_of_no_forward_events hLength hLeft hBottom hBottomPeriod hM hNest hCap
  obtain ⟨R, hPhase, _, _, right, ports, _, hPort⟩ :=
    Z.wholeOutside_of_no_backward_events hLength hRight hTop hGuard hM hNest
  have hDisj := Z.wholeOutside_no_backward_physical_disjoint hLength hRight hSpace hNest
  have hEmpty : regionChargeToArrayLaurent P M movie (finiteRegionCharge P ∅) = 0 := by simp [finiteRegionCharge]
  have hCharge : regionChargeToArrayLaurent P M movie (finiteRegionCharge P (L.below (A.lower movie))) =
      regionChargeToArrayLaurent P M movie (finiteRegionCharge P (R.below S.outsideStart)) :=
    W.outsideArrays_mappedChargeEq hM hBottomPeriod hLength hPeriod hRaw hZero L R ∅ rightPorts
      left right (Finset.disjoint_empty_right _) hDisj hEmpty hPort
  have hArrayEmpty : L.below (A.lower movie) = ∅ := by
    simp [L, ArrayBoundary.empty, ArrayBoundary.below, arrayInputPrefix]
  rw [hArrayEmpty, hEmpty] at hCharge
  exact ⟨R, hPhase, left, right, hDisj, hPort, hCharge.symm, W.no_runChannels_of_no_clusters hNone⟩

end UpperCapMachineOutput
end ContinuousRectangleTilings.ScheduledMovieRealization
