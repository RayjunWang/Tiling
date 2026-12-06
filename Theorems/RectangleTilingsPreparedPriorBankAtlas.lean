import Theorems.RectangleTilingsActualPriorOrdinaryAtlas
import Theorems.RectangleTilingsActualOutsideStock

/-! Build the finer ordinary atlas from the actual occupied addresses of
the common staged bank. -/

set_option autoImplicit false
set_option maxHeartbeats 16000000
noncomputable section

namespace ContinuousRectangleTilings.ActualDirectionalMoviePlan

open ProjectedArray LiteralCohortTags
open scoped Classical

theorem bank_side_period
    {P : Finset (Box 4)} {M : ℕ+} {movie : Fin 4}
    {U : ActualDirectionalMovieStartup P M movie} {R : ActualDirectionalPlanRequests} {K B0 : ℕ}
    (L : ActualDirectionalMoviePlan U R K B0) :
    (M : ℕ) ∣ L.machine.spatial.bankSide := by
  have hMesh := L.ordinary.hMeshM.trans L.bank_period_ordinary
  have hWidth := ActualMachineGridBankScalars.choose_lane_width M L.bankMesh U.machine L.machine.collars L.rooms
    B0 L.machine.width L.machine.depth L.machine.exteriorFat L.machine.exteriorClearance
    L.machine.budget.numerics.sourceGuard L.machine.budget.numerics.ambientMinimum
  rw [← L.machine.spatial_eq] at hWidth
  rw [hWidth.2]
  exact hMesh.trans (dvd_mul_right _ _)

theorem exists_preparedPriorBankAtlas_three {P : Finset (Box 4)} (hP : TwoAxisCondition P) (movie : Fin 4) :
    ∃ minimum : ℕ, 0 < minimum ∧
    minimum = (PriorBankStock.exists_uniform_ordinaryAtlas_from_prior_three hP movie).choose ∧
    ∀ (M : ℕ+) (hM : ∀ Q ∈ P, ∀ j, (Q j : ℕ) ∣ (M : ℕ))
      {U : ActualDirectionalMovieStartup P M movie} {R : ActualDirectionalPlanRequests} {K B0 : ℕ}
      {L : ActualDirectionalMoviePlan U R K B0},
    minimum = U.bankMinimum →
    ∀ {ι : Type} [DecidableEq ι] {A : HalfOpenLatticeBox 4} {I : Finset ι}
      {B : ι → HalfOpenLatticeBox 4} {kind : ι → DirectionalHoleKind movie} {top : ℕ}
      {S : ScheduledDirectionalMovie P A I B movie M kind U.floor.bottom top L.ScheduledLength
        (L.machine.schedule.gap K) K (L.machine.schedule.maxWidth K B0) (L.machine.schedule.expansion B0)
        U.early.oldSide U.early.oldCount}
      {W : ScheduledMovieRealization S} {clearance size : ℕ}
      (V : L.Prepared W 0 clearance size) (physical : Finset (Site 3))
      (X : PriorBankStock V.localBank L.machine.spatial.slack
        (L.sourceStock U.bankMinimum (projectedLatticeBox A movie)) physical),
    let slots := ↥((Finset.univ : Finset L.BankKey).product (Finset.univ : Finset (Fin 3)))
    let addr (p : X.Key) : slots :=
      ⟨(X.address p, (X.parked p).normal), Finset.mem_product.mpr ⟨X.key_mem p, Finset.mem_univ _⟩⟩
    ∃ occupied : slots → Option (PeriodicMovieClip M movie),
      (∀ p : X.Key, occupied (addr p) = some (X.parked p)) ∧
      (∀ s Q, occupied s = some Q ↔ ∃ p : X.Key, s = addr p ∧ Q = X.parked p) ∧
      Finset.univ.biUnion (fun s => PreselectedTransverseLanes.occupiedFootprint (occupied s)) = physical ∧
      ∃ E : OrdinaryStationaryAtlas (deleteAxisPalette P movie) (projectedLatticeBox A movie) 0
        L.ordinary.mesh L.ordinary.chartFat (L.machine.spatial.bankSide + 2)
        (fun s => PreselectedTransverseLanes.occupiedFootprint (occupied s)) (fun s : slots => s.val.2),
        E.box = fun p => V.bank.box p.val := by
  let chooseBank := PriorBankStock.exists_uniform_ordinaryAtlas_from_prior_three hP movie
  let minimum := chooseBank.choose
  have make := chooseBank.choose_spec.2
  refine ⟨minimum, chooseBank.choose_spec.1, rfl, ?_⟩
  intro M hM U R K B0 L hMin ι _ A I B kind top S W clearance size V physical X
  have hSize (j : Fin 3) : (minimum : ℤ) ≤
      (projectedLatticeBox A movie).upper j - (projectedLatticeBox A movie).lower j := by
    rw [hMin]
    exact (Int.ofNat_le.mpr (L.bank_minimum_ambient.trans (L.machine.scheduleAmbient.trans V.size_le))).trans
      (V.ambient (movie.succAbove j))
  exact make M hM V.localBank _ _ physical X L.ordinary.mesh L.ordinary.chartFat
    (stockRodMinimum U U.bankMinimum) U.machine.rawBound (stockRodClearance U U.bankMinimum)
    L.bank_period_ordinary (fun j => Int.ModEq.refl 0) (by change minimum ≤ _; rw [hMin]; exact L.bank_minimum_side)
    (by change minimum ≤ _; rw [hMin]; exact L.bank_minimum_slack) L.bank_fat_margin ((Nat.succ_pos _).trans_le L.cap_bank_margin)
    (L.capSourceGap.trans_le L.cap_local_gap) L.bank_side_period hSize
    (by change minimum ≤ _; rw [hMin]; exact le_max_left _ _) (by change minimum ≤ _; rw [hMin]; exact le_max_left _ _) (fun p => (X.source p).rod)

end ContinuousRectangleTilings.ActualDirectionalMoviePlan