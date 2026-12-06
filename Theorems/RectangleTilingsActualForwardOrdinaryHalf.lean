import Theorems.RectangleTilingsForwardOrdinaryEventExecution
import Theorems.RectangleTilingsActualDirectionalHeldSolvers
import Theorems.RectangleTilingsActualPreparedBridgeRetiming

/-! Run the ordinary forward schedule with the selected count-first atlas
solvers and collect its actual positive left half. -/
set_option autoImplicit false
set_option maxHeartbeats 15500000
set_option maxRecDepth 17500
noncomputable section

namespace ContinuousRectangleTilings.ActualDirectionalMoviePlan.Prepared

open ProjectedArray LiteralCohortTags ScheduledMovieRealization RectilinearNetworkSkeleton
open scoped Classical

theorem exists_compilesForwardAtlases_four {P : Finset (Box 4)} (hP : TwoAxisCondition P) (movie : Fin 4) :
    ∃ bankMinimum : ℕ, 0 < bankMinimum ∧
    bankMinimum = (PriorBankStock.exists_uniform_ordinaryAtlas_from_prior_three hP movie).choose ∧
    ∀ (M : ℕ+) (hM : ∀ T ∈ P, ∀ j, (T j : ℕ) ∣ (M : ℕ))
      {U : ActualDirectionalMovieStartup P M movie} {R : ActualDirectionalPlanRequests} {K B0 : ℕ}
      (L : ActualDirectionalMoviePlan U R K B0)
      {ι : Type} [DecidableEq ι] {A : HalfOpenLatticeBox 4} {I : Finset ι}
      {B : ι → HalfOpenLatticeBox 4} {kind : ι → DirectionalHoleKind movie} {top : ℕ}
      {S : ScheduledDirectionalMovie P A I B movie M kind U.floor.bottom top L.ScheduledLength
        (L.machine.schedule.gap K) K (L.machine.schedule.maxWidth K B0) (L.machine.schedule.expansion B0) U.early.oldSide U.early.oldCount}
      {W : ScheduledMovieRealization S} {clearance size : ℕ}
      (V : L.Prepared W 0 clearance size),
    bankMinimum = U.bankMinimum →
    ActualOrdinaryHeldAtlasAt P M movie U.scale L.D.ordinary.arrayBound
      (R.ordinaryHeldGap L.D.ordinary.arrayBound) (R.ordinaryHeldDepth L.D.ordinary.arrayBound) →
    V.CompilesForwardAtlases := by
  let select := PriorBankStock.exists_uniform_ordinaryAtlas_from_prior_three hP movie
  let bankMinimum := select.choose
  have makeBank := select.choose_spec.2
  refine ⟨bankMinimum, select.choose_spec.1, rfl, ?_⟩
  intro M hM U R K B0 L ι _ A I B kind top S W clearance size V hBankEq makeHeld k held H prior X
  let base := projectedLatticeBox A movie
  have hChartPos : 0 < L.ordinary.chartFat := M.pos.trans_le ((Nat.le_add_left _ _).trans L.ordinary.hChartWall)
  have hMeshPos : 0 < L.ordinary.mesh := hChartPos.trans_le L.ordinary.hMeshChart
  have hMeshM : (M : ℕ) ∣ L.ordinary.mesh := L.ordinary.hMeshM
  have hBankMesh := hMeshM.trans L.bank_period_ordinary
  have hBankBounds := ActualMachineGridBankScalars.choose_bank_bounds M L.bankMesh U.machine L.machine.collars L.rooms B0
    L.machine.width L.machine.depth L.machine.exteriorFat L.machine.exteriorClearance L.machine.budget.numerics.sourceGuard
    L.machine.budget.numerics.ambientMinimum
  rw [← L.machine.spatial_eq] at hBankBounds
  have hBankPeriod := hBankMesh.trans hBankBounds.1
  have hMargin : 0 < L.machine.spatial.bankMargin := by have h := L.cap_bank_margin; omega
  have hGap : 0 < L.rooms.laneGap := L.capSourceGap.trans_le L.cap_local_gap
  have hAmbient (j : Fin 3) : (bankMinimum : ℤ) ≤ base.upper j - base.lower j :=
    (Int.ofNat_le.mpr (hBankEq.symm ▸ L.bank_minimum_ambient.trans (L.machine.scheduleAmbient.trans V.size_le))).trans
      (V.ambient (movie.succAbove j))
  have hBankFloor : bankMinimum ≤ stockRodMinimum U U.bankMinimum := hBankEq.symm ▸ le_max_left _ _
  have hClearFloor : bankMinimum ≤ stockRodClearance U U.bankMinimum := hBankEq.symm ▸ le_max_left _ _
  obtain ⟨occupied, hEach, hRead, hUnion, bank, hBank⟩ := makeBank M hM V.localBank L.machine.spatial.slack
    (L.sourceStock U.bankMinimum base) prior X L.ordinary.mesh L.ordinary.chartFat (stockRodMinimum U U.bankMinimum)
    U.machine.rawBound (stockRodClearance U U.bankMinimum) L.bank_period_ordinary (fun _ => Int.ModEq.refl _)
    (by simpa only [← hBankEq] using L.bank_minimum_side) (by simpa only [← hBankEq] using L.bank_minimum_slack)
    L.bank_fat_margin hMargin hGap
    hBankPeriod hAmbient hBankFloor hClearFloor (fun p => (X.source p).rod)
  have hOuter : (max L.ordinary.chartFat 1 : ℕ) ≤ L.machine.spatial.outerMargin := by
    have h := L.ordinary_inset
    unfold OrdinaryLateScalars.inset gridPitch at h
    have h' := Int.natCast_pos.mpr hMeshPos
    exact Int.ofNat_le.mp (by omega)
  have hRoom (t : MovieEndpointTag M (ActualOutsideMovieScalars.eventSlots K)) (j : Fin 3) :
      base.lower j + (max L.ordinary.chartFat 1 : ℕ) ≤ (V.grid.room t).lower j ∧
      (V.grid.room t).upper j + (max L.ordinary.chartFat 1 : ℕ) ≤ base.upper j := by
    dsimp only [base]
    have h := V.grid.wall j
    have hm := Int.ofNat_le.mpr hOuter
    have hr := V.grid.roomNested t j
    constructor <;> omega
  obtain ⟨stored, hStored, hStore⟩ := makeHeld base V.grid.room L.ordinary.mesh L.ordinary.chartFat
    L.ordinary.arrayGap H.ordinary H.catalogue (fun _ => 0) hMeshPos L.ordinary.hMeshChart hMeshM
    L.held_ordinary_gap L.held_ordinary_depth H.arrays hRoom
  refine ⟨⟨occupied, hEach, hRead, hUnion, bank, hBank, stored.weakenWidth L.held_ordinary_width, hStored, ?_⟩⟩
  rw [H.support_read]
  simpa [ForwardHeldActual, ArrayBoundary.footprintSupport, ArrayBoundary.empty] using hStore

theorem exists_producesLeft_four {P : Finset (Box 4)} (hP : TwoAxisCondition P) (movie : Fin 4) :
    ∃ registryMinimum bankMinimum : ℕ, 0 < registryMinimum ∧ 0 < bankMinimum ∧
    registryMinimum = (exists_actualOrdinaryBirth_of_atlases_four hP movie).choose ∧
    bankMinimum = (PriorBankStock.exists_uniform_ordinaryAtlas_from_prior_three hP movie).choose ∧
    ∀ (M : ℕ+) (hM : ∀ T ∈ P, ∀ j, (T j : ℕ) ∣ (M : ℕ))
      {U : ActualDirectionalMovieStartup P M movie} {R : ActualDirectionalPlanRequests} {K B0 : ℕ}
      (L : ActualDirectionalMoviePlan U R K B0)
      {ι : Type} [DecidableEq ι] {A : HalfOpenLatticeBox 4} {I : Finset ι}
      {B : ι → HalfOpenLatticeBox 4} {kind : ι → DirectionalHoleKind movie} {top : ℕ}
      {S : ScheduledDirectionalMovie P A I B movie M kind U.floor.bottom top L.ScheduledLength
        (L.machine.schedule.gap K) K (L.machine.schedule.maxWidth K B0) (L.machine.schedule.expansion B0) U.early.oldSide U.early.oldCount}
      {W : ScheduledMovieRealization S} {clearance size : ℕ}
      (V : L.Prepared W 0 clearance size) (pack : InwardRunPackets (W := W) (L := L)),
    registryMinimum = U.registryMinimum → bankMinimum = U.bankMinimum →
    ActualOrdinaryHeldAtlasAt P M movie U.scale L.D.ordinary.arrayBound
      (R.ordinaryHeldGap L.D.ordinary.arrayBound) (R.ordinaryHeldDepth L.D.ordinary.arrayBound) →
    (∀ X : StraightMovieBridge M movie, (∀ j, j ≠ X.outgoing.normal →
      (U.bridgeMinimum : ℤ) ≤ X.outgoing.footprint.upper j - X.outgoing.footprint.lower j) → FiniteRegionTiling P X.cells) →
    Prepared.producesLeft L V pack := by
  obtain ⟨registryMinimum, hRegistry, hRegistryEq, compileCells⟩ := exists_forwardOrdinaryCellBuilder_four hP movie
  obtain ⟨bankMinimum, hBank, hBankEq, compileAtlases⟩ := exists_compilesForwardAtlases_four hP movie
  refine ⟨registryMinimum, bankMinimum, hRegistry, hBank, hRegistryEq, hBankEq, ?_⟩
  intro M hM U R K B0 L ι _ A I B kind top S W clearance size V pack hReg hBank makeHeld bridge
  have hCells := compileCells M hM L V pack hReg (compileAtlases M hM L V hBank makeHeld) bridge
    U.cap_terminal_port L.ordinary_array_native_gap
  exact V.producesLeft_of_forwardOrdinaryCells pack hP hM (L.sourceStock U.bankMinimum (projectedLatticeBox A movie))
    (fun _ => L.sourceStock_for_machine) ((le_max_right _ _).trans ((le_max_right _ _).trans L.bank_stock_margin))
    (V.leftRetiming bridge) hCells

end ContinuousRectangleTilings.ActualDirectionalMoviePlan.Prepared
