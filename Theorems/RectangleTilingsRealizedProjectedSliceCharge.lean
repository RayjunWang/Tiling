import Theorems.RectangleTilingsRealizedPhysicalGeometry
import Theorems.RectangleTilingsClosedRealizedMovie
import Theorems.RectangleTilingsProtectedPositiveUnion

/-! Run wrapping preserves the projected charge at every exact movie
slice, even when a wrapper is present before the original run starts. -/

set_option autoImplicit false
set_option maxHeartbeats 1400000

namespace ContinuousRectangleTilings

open scoped BigOperators

theorem ScheduledRunFootprint.original_projected_neutral
    {P : Finset (Box 4)} {A B : HalfOpenLatticeBox 4} {movie normal : Fin 4}
    {M bottom top expansion : ℕ} {band : EventInterval}
    (F : ScheduledRunFootprint A B movie normal M bottom top expansion band) (hne : normal ≠ movie)
    (M₁ : ℕ+) (hEq : (M₁ : ℕ) = M) (hP : TwoAxisCondition P)
    (hM : ∀ T ∈ P, ∀ j, (T j : ℕ) ∣ M) :
    finiteRegionCharge (deleteAxisPalette P movie) (projectedLatticeBox B movie).finsetCells = 0 := by
  obtain ⟨k, hk⟩ := Fin.exists_succAbove_eq hne
  have hMQ (T : Box 3) (hT : T ∈ deleteAxisPalette P movie) (j : Fin 3) : (T j : ℕ) ∣ (M₁ : ℕ) := by
    obtain ⟨U, hU, rfl⟩ := Finset.mem_image.mp hT
    rw [hEq]
    exact hM U hU (movie.succAbove j)
  apply (hP.deleteAxisPalette movie).finiteRegionCharge_periodicSide_three M₁ hMQ
    (projectedLatticeBox B movie) (fun j => (F.geometry.contains_hole (movie.succAbove j)).2.1) k
  change ((M₁ : ℕ) : ℤ) ∣ B.upper (movie.succAbove k) - B.lower (movie.succAbove k)
  rw [hEq, hk, ← F.geometry.normal_exact.1, ← F.geometry.normal_exact.2]
  exact F.periodic_base normal hne

private theorem projectedRegionSlice_biUnion_charge {Q : Finset (Box 3)} {α : Type}
    (movie : Fin 4) (z : ℤ) (I : Finset α) (U : α → Finset (Site 4))
    (hU : (I : Set α).PairwiseDisjoint U) :
    finiteRegionCharge Q (projectedRegionSlice movie z (I.biUnion U)) =
      ∑ p ∈ I, finiteRegionCharge Q (projectedRegionSlice movie z (U p)) := by
  have h := show projectedRegionSlice movie z (I.biUnion U) =
      I.biUnion (fun p => projectedRegionSlice movie z (U p)) from by
    ext v
    simp only [mem_projectedRegionSlice, Finset.mem_biUnion]
  rw [h]
  unfold finiteRegionCharge
  apply Finset.sum_biUnion
  intro p hp q hq hpq
  apply Finset.disjoint_left.mpr
  intro v hv hw
  exact Finset.disjoint_left.mp (hU hp hq hpq) ((mem_projectedRegionSlice _ _ _ _).mp hv)
    ((mem_projectedRegionSlice _ _ _ _).mp hw)

private theorem projectedRegionSlice_charge_zero_of_box {Q : Finset (Box 3)}
    (movie : Fin 4) (z : ℤ) (B : HalfOpenLatticeBox 4)
    (hQ : finiteRegionCharge Q (projectedLatticeBox B movie).finsetCells = 0) :
    finiteRegionCharge Q (projectedRegionSlice movie z B.finsetCells) = 0 := by
  rw [← runGeometryCells_eq_finsetCells_palette]
  by_cases hz : B.lower movie ≤ z ∧ z < B.upper movie
  · rw [projectedRegionSlice_box _ _ _ hz]
    exact hQ
  · rw [projectedRegionSlice_box_empty _ _ _ hz]
    simp only [finiteRegionCharge, Finset.sum_empty]

namespace ScheduledMovieRealization

variable {ι : Type} [DecidableEq ι] {P : Finset (Box 4)} {A : HalfOpenLatticeBox 4}
  {I : Finset ι} {B : ι → HalfOpenLatticeBox 4} {movie : Fin 4} {M : ℕ+}
  {kind : ι → DirectionalHoleKind movie}
  {bottom top length gap countBound maxWidth oldExpansion oldA oldK : ℕ}
  {S : ScheduledDirectionalMovie P A I B movie M kind bottom top length gap countBound maxWidth oldExpansion oldA oldK}
  (R : ScheduledMovieRealization S)

theorem wrappedProjectedSlice_charge_eq_raw (hP : TwoAxisCondition P)
    (hM : ∀ T ∈ P, ∀ j, (T j : ℕ) ∣ (M : ℕ))
    (hRaw : (I : Set ι).PairwiseDisjoint fun p => (B p).finsetCells) (z : ℤ) :
    finiteRegionCharge (deleteAxisPalette P movie) (projectedRegionSlice movie z R.wrappedPhysical) =
      finiteRegionCharge (deleteAxisPalette P movie) (projectedRegionSlice movie z R.rawPhysical) := by
  let Q := deleteAxisPalette P movie
  change finiteRegionCharge Q (projectedRegionSlice movie z (I.biUnion fun p => (R.physicalBox p).finsetCells)) =
    finiteRegionCharge Q (projectedRegionSlice movie z (I.biUnion fun p => (B p).finsetCells))
  rw [projectedRegionSlice_biUnion_charge movie z I _ (R.physicalBox_pairwise hRaw),
    projectedRegionSlice_biUnion_charge movie z I _ hRaw]
  apply Finset.sum_congr rfl
  intro p hp
  change finiteRegionCharge Q (projectedRegionSlice movie z (R.physicalBox p).finsetCells) =
    finiteRegionCharge Q (projectedRegionSlice movie z (B p).finsetCells)
  cases hr : (kind p).isBaseRun
  · rw [R.physicalBox_eq_native p hr]
  · let q : PhysicalRunIndex I kind := ⟨p, hp, hr⟩
    have hqr : R.physicalBox p = (R.runFootprint q).reserve := R.physicalBox_eq_run q
    have hReserve := projectedRegionSlice_charge_zero_of_box movie z (R.runFootprint q).reserve
      ((R.runFootprint q).projected_neutral hP hM)
    have hOriginal := projectedRegionSlice_charge_zero_of_box movie z (B p)
      ((R.runFootprint q).original_projected_neutral (physicalRunAxis q).property M rfl hP hM)
    rw [hqr, hReserve, hOriginal]

theorem projectedSlice_wrappedResidual_charge_zero (hP : TwoAxisCondition P)
    (hM : ∀ T ∈ P, ∀ j, (T j : ℕ) ∣ (M : ℕ))
    (hRaw : (I : Set ι).PairwiseDisjoint fun p => (B p).finsetCells)
    (hNest : ∀ p ∈ I, (B p).IsNestedIn A)
    (hZero : finiteRegionCharge P (A.finsetCells \ R.rawPhysical) = 0) (z : ℤ) :
    finiteRegionCharge (deleteAxisPalette P movie)
      (projectedRegionSlice movie z (A.finsetCells \ R.wrappedPhysical)) = 0 := by
  have hAWrap := R.wrappedPhysical_subset_ambient hNest
  have hSub {U : Finset (Site 4)} (hU : U ⊆ A.finsetCells) :
      projectedRegionSlice movie z U ⊆ projectedRegionSlice movie z A.finsetCells := by
    intro u hu
    exact (mem_projectedRegionSlice _ _ _ _).mpr (hU ((mem_projectedRegionSlice _ _ _ _).mp hu))
  have hRawSlice := finiteRegionCharge_projectedSlice_eq_zero P movie z _ hZero
  rw [projectedRegionSlice_sdiff, finiteRegionCharge_sdiff_of_subset _ _ _
    (hSub (R.raw_subset_wrapped.trans hAWrap))] at hRawSlice
  rw [projectedRegionSlice_sdiff, finiteRegionCharge_sdiff_of_subset _ _ _ (hSub hAWrap),
    R.wrappedProjectedSlice_charge_eq_raw hP hM hRaw]
  exact hRawSlice

end ScheduledMovieRealization

end ContinuousRectangleTilings
