import Theorems.RectangleTilingsMiddleCollectorSeedFromPositions

/-! Store the actual checked phase compiler once at its early cutoff.
This is constructed from the proved positive phase theorem; callers supply
original geometric seeds and the independently selected numerical target solver. -/

set_option autoImplicit false
set_option maxHeartbeats 15000000
noncomputable section
namespace ContinuousRectangleTilings
open StraightMovieBridge
open scoped Classical

def ActiveCollectorSeedCompiler (P : Finset (Box 4)) (cutoff : ℕ) : Prop :=
  ∀ (M : ℕ+) (_hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)), cutoff ≤ (M : ℕ) →
  ∀ {ι κ : Type} (movie : Fin 4) (A : HalfOpenLatticeBox 3) (physical : Finset (Site 3))
    (J : Finset ι) (X : ι → StraightMovieBridge M movie)
    (K : Finset κ) (Y : κ → StraightMovieBridge M movie) (r : CollectorPhaseGroup M)
    (time : ℤ) (height minimum nativeCount carrierCount oldBound oldClear C mesh frameBound : ℕ),
  ActiveCollectorPhaseSeed cutoff P M movie A physical J X K Y r time height
    minimum nativeCount carrierCount oldBound oldClear C mesh →
  oldBound + 2 * oldClear ≤ frameBound →
  (∀ B : HalfOpenLatticeBox 3, ∀ stationary ports : Finset (Site 3),
    BoundaryGroupedBlockData minimum nativeCount carrierCount 1 oldBound oldClear C mesh frameBound B stationary ports →
    finiteRegionCharge (phaseTargetBlockPalette P movie r.1) (B.finsetCells \ (stationary ∪ ports)) = 0 →
    FiniteRegionTiling (phaseTargetBlockPalette P movie r.1) (B.finsetCells \ (stationary ∪ ports))) →
  finiteRegionCharge (deleteAxisPalette P movie) (A.finsetCells \ physical) = 0 →
  (J.disjSum K : Set (ι ⊕ κ)).PairwiseDisjoint (fun p => (actualCollectorTerminal X Y p).movieCells) →
  finiteRegionCharge P ((J.disjSum K).biUnion (fun p => (actualCollectorTerminal X Y p).movieCells)) = 0 →
  FiniteRegionTiling P (extrudedRegion movie time height
    (A.finsetCells \ (physical ∪ continuingCollectorLanes J X (actualCollectorReceive X)
      K Y (actualCollectorEmit Y) (collectorPhaseIndex M r).val)) \
    ((J.disjSum K).filter (fun p => (actualCollectorTerminal X Y p).phaseGroup = r)).biUnion
      (fun p => (actualCollectorTerminal X Y p).movieCells))

theorem TwoAxisCondition.exists_activeCollectorSeedCompiler {P : Finset (Box 4)} (hP : TwoAxisCondition P) :
    ∃ cutoff : ℕ, 0 < cutoff ∧ ActiveCollectorSeedCompiler P cutoff := by
  obtain ⟨cutoff, hCutoff, construct⟩ := hP.exists_uniform_positiveActiveActualMiddleCollectorPhase_four
  refine ⟨cutoff, hCutoff, ?_⟩
  intro M hM hCutM ι κ movie A physical J X K Y r time height minimum nativeCount carrierCount
    oldBound oldClear C mesh frameBound S hFrame target hAmbient hTerminal hZero
  letI : Fintype S.physicalKey := S.finite
  exact construct M hM movie A J X K Y S.boxes physical r S.pad S.window time height C mesh S.fine
    S.registeredGap S.loss S.bound S.earlyGap minimum S.spineMinimum S.capMinimum S.physicalBound
    S.spineNativeCount S.spineForeignCount nativeCount carrierCount oldBound oldClear S.guard S.width S.normalSize
    S.hC S.hFine S.hDiv S.hTime S.hLateral S.hOrder S.solve S.hSourceCount S.hForeignCount S.hNativeCount
    S.hCarrierCount S.hPad S.hGap S.hRegisteredGuard S.hRegisteredClip S.hRegisteredZero S.hNormal S.hTransverse
    S.hBoxNest S.hBoxSize S.hBoxWalls S.hBoxPair S.hBoxClip S.hClip S.hClipWalls S.hClipSpineWalls S.hClipPair
    S.hPhysicalSub S.hPatch hAmbient S.hLoss hCutM S.hPeriod S.hFineM S.hFloor S.hSpan S.hWindow S.hRawNest
    S.hRawWidth S.hRawShort S.hOwnWall S.hFarOwn S.hRawShortWalls S.hRawPair S.hRawRegistry
    frameBound hFrame target hTerminal hZero

end ContinuousRectangleTilings
