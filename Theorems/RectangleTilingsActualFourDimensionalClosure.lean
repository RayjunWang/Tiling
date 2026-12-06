import Theorems.RectangleTilingsActualForwardOrdinaryHalf
import Theorems.RectangleTilingsPreparedRightCapBranches
import Theorems.RectangleTilingsPreparedPriorBankAtlas
import Theorems.RectangleTilingsRawCapOrdinaryAtlas

/-! Choose all palette-only thresholds before selecting the period. The
same held-room, prior-bank and bridge solvers are used throughout. -/
set_option autoImplicit false
set_option maxHeartbeats 17000000
noncomputable section

namespace ContinuousRectangleTilings

open ProjectedArray

def TwoAxisCondition.CompilesPreparedRight {P : Finset (Box 4)}
    (hP : TwoAxisCondition P) (movie : Fin 4) : Prop :=
  ∀ (M : ℕ+) (hM : ∀ T ∈ P, ∀ j, (T j : ℕ) ∣ (M : ℕ))
    (U : ActualDirectionalMovieStartup P M movie)
    (solver : ActualDirectionalHeldSolvers P M movie U.scale),
    (ActualDirectionalMoviePlan.Prepared.exists_actualOrdinaryBirth_of_atlases_four hP movie).choose = U.registryMinimum →
    (PriorBankStock.exists_uniform_ordinaryAtlas_from_prior_three hP movie).choose = U.bankMinimum →
    (exists_rawCapOrdinaryAtlas_four hP movie).choose ≤ U.bridgeMinimum →
    (exists_rawCapOrdinaryAtlas_four hP movie).choose ≤ (M : ℕ) →
    (∀ X : StraightMovieBridge M movie,
      (∀ j ≠ X.outgoing.normal, (U.bridgeMinimum : ℤ) ≤ X.outgoing.footprint.upper j - X.outgoing.footprint.lower j) →
        FiniteRegionTiling P X.cells) →
    ∀ {K B0 : ℕ}, U.early.minimum ≤ B0 →
    ∀ (L : ActualDirectionalMoviePlan U solver.requests K B0)
      {ι : Type} [DecidableEq ι] {A : HalfOpenLatticeBox 4} {I : Finset ι}
      {B : ι → HalfOpenLatticeBox 4} {kind : ι → DirectionalHoleKind movie} {top : ℕ}
      {S : ScheduledDirectionalMovie P A I B movie M kind U.floor.bottom top L.ScheduledLength
        (L.machine.schedule.gap K) K (L.machine.schedule.maxWidth K B0) (L.machine.schedule.expansion B0)
        U.early.oldSide U.early.oldCount}
      {W : ScheduledMovieRealization S} {clearance size : ℕ}
      (V : L.Prepared W 0 clearance size) (pack : ActualDirectionalMoviePlan.InwardRunPackets (W := W) (L := L)),
      ActualDirectionalMoviePlan.Prepared.producesRight L V pack

theorem TwoAxisCondition.hasContinuousTiling_four_of_preparedRight {P : Finset (Box 4)}
    (hP : TwoAxisCondition P) (hV : VolumeGCDOne P)
    (right : hP.CompilesPreparedRight (3 : Fin 4)) : HasContinuousTiling P := by
  let movie : Fin 4 := 3
  obtain ⟨registry, bank, _, _, hReg, hBank, left⟩ :=
    ActualDirectionalMoviePlan.Prepared.exists_producesLeft_four hP movie
  obtain ⟨bridge, _, tile⟩ := StraightMovieBridge.exists_uniform_positive hP movie
  let rawThreshold := (exists_rawCapOrdinaryAtlas_four hP movie).choose
  obtain ⟨threshold, _, start⟩ :=
    hP.exists_actualDirectionalWithHeldSolvers_four movie registry bank (max bridge rawThreshold)
  refine hasContinuousTiling_four_of_largePeriodDirectionalFillers hV hP (max threshold rawThreshold) ?_
  intro M hM hLarge
  obtain ⟨U, hr, hb, hh, ⟨solver⟩⟩ := start M hM ((le_max_left _ _).trans hLarge)
  have hEarly : rawThreshold ≤ U.bridgeMinimum := hh.symm ▸ le_max_right bridge rawThreshold
  have hPeriod : rawThreshold ≤ (M : ℕ) := (le_max_right _ _).trans hLarge
  have hTile (X : StraightMovieBridge M movie) (hWide : ∀ j ≠ X.outgoing.normal,
      (U.bridgeMinimum : ℤ) ≤ X.outgoing.footprint.upper j - X.outgoing.footprint.lower j) :
      FiniteRegionTiling P X.cells :=
    tile M hM X (fun j hj => (Int.ofNat_le.mpr (hh.symm ▸ le_max_left bridge rawThreshold)).trans (hWide j hj))
  refine U.uniformFiller_of_actualOutside hP hM 0 (fun _ _ => solver.requests) ?_
  intro K B0 hB0 L
  apply L.executesOutside_of_actualSides 0
  · intro ι inst A I B kind top S W clearance size V pack
    exact left M hM L V pack hr.symm hb.symm (solver.ordinary L.D.ordinary.arrayBound) hTile
  · exact right M hM U solver (hReg.symm.trans hr.symm) (hBank.symm.trans hb.symm) hEarly hPeriod hTile hB0 L

end ContinuousRectangleTilings
