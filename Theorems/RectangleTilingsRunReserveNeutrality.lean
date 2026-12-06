import Theorems.RectangleTilingsRunAllocation
import Theorems.RectangleTilingsPhysicalArrayClosure
import Theorems.RectangleTilingsPeriodicProcessorDomain

/-! The array and movie charges do not see the temporary long-run reserves. -/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

namespace ScheduledRunPacket

variable {P : Finset (Box 4)} {A B : HalfOpenLatticeBox 4} {movie normal : Fin 4}
variable {M bottom top expansion minSide maxPorts : ℕ} {band : EventInterval}

theorem projected_neutral (hP : TwoAxisCondition P) 
    (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ M)
    (R : ScheduledRunPacket P A B movie normal M bottom top expansion minSide maxPorts band) :
    finiteRegionCharge (deleteAxisPalette P movie) (projectedLatticeBox R.reserve movie).finsetCells = 0 := by
  have hSides (T : Box 3) (hT : T ∈ deleteAxisPalette P movie) (j : Fin 3) : (T j : ℕ) ∣ M := by
    obtain ⟨U, hU, rfl⟩ := Finset.mem_image.mp hT
    exact hM U hU (movie.succAbove j)
  have h0 := R.periodic_base (movie.succAbove 0) (Fin.succAbove_ne _ _)
  exact (hP.deleteAxisPalette movie).finiteRegionCharge_periodicSide_three M hSides
    (projectedLatticeBox R.reserve movie) (fun j => (R.geometry.in_ambient (movie.succAbove j)).2.1) 0 h0

/-- The original four-dimensional charge in the array quotient vanishes
for every part reserved through a constant-height movie interval. -/
theorem array_charge_zero (M' : ℕ+) (hM' : (M' : ℕ) = M)
    (R : ScheduledRunPacket P A B movie normal M bottom top expansion minSide maxPorts band)
    (start : ℤ) (height : ℕ) :
    ProjectedArray.regionChargeToArrayLaurent P M' movie
      (finiteRegionCharge P (extrudedRegion movie start height (projectedLatticeBox R.reserve movie).finsetCells)) = 0 := by
  apply ProjectedArray.mappedCharge_extruded_periodicSide M' movie (projectedLatticeBox R.reserve movie)
    (fun j => (R.geometry.in_ambient (movie.succAbove j)).2.1) 0
  rw [hM']
  exact R.periodic_base (movie.succAbove 0) (Fin.succAbove_ne _ _)

/-- Reserving a complete run never introduces a new array term. Its
actual physical box already has a periodic base side. -/
theorem original_array_charge_zero (M' : ℕ+) (hM' : (M' : ℕ) = M)
    (R : ScheduledRunPacket P A B movie normal M bottom top expansion minSide maxPorts band)
    (hne : normal ≠ movie) (start : ℤ) (height : ℕ) :
    ProjectedArray.regionChargeToArrayLaurent P M' movie
      (finiteRegionCharge P (extrudedRegion movie start height (projectedLatticeBox B movie).finsetCells)) = 0 := by
  obtain he | ⟨j, hj⟩ := Fin.eq_self_or_eq_succAbove movie normal
  · exact False.elim (hne he)
  apply ProjectedArray.mappedCharge_extruded_periodicSide M' movie (projectedLatticeBox B movie)
    (fun k => (R.geometry.contains_hole (movie.succAbove k)).2.1) j
  rw [hM']
  change (M : ℤ) ∣ B.upper (movie.succAbove j) - B.lower (movie.succAbove j)
  rw [← hj, ← R.geometry.normal_exact.1, ← R.geometry.normal_exact.2]
  exact R.periodic_base normal hne

end ScheduledRunPacket

/-- Removing any separated family of projected-neutral temporary
reserves preserves the exact charge of the physical projected slice. -/
theorem finiteRegionCharge_sdiff_neutral_reserves {d : ℕ} {P : Finset (Box d)}
    {ι : Type*} (U : Finset (Site d)) (I : Finset ι) (reserve : ι → Finset (Site d))
    (hSub : ∀ p ∈ I, reserve p ⊆ U) (hPair : (I : Set ι).PairwiseDisjoint reserve)
    (hCharge : ∀ p ∈ I, finiteRegionCharge P (reserve p) = 0) :
    finiteRegionCharge P (U \ I.biUnion reserve) = finiteRegionCharge P U := by
  have hU : I.biUnion reserve ⊆ U := Finset.biUnion_subset.mpr hSub
  have hZ : finiteRegionCharge P (I.biUnion reserve) = 0 := by
    unfold finiteRegionCharge
    rw [Finset.sum_biUnion hPair]
    exact Finset.sum_eq_zero hCharge
  rw [finiteRegionCharge_sdiff_of_subset _ _ _ hU, hZ, sub_zero]

end ContinuousRectangleTilings

