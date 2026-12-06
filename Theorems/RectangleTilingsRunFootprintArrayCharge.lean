import Theorems.RectangleTilingsScheduledRunArrayCharge
import Theorems.RectangleTilingsScheduledRunFootprint

/-! The mapped array charge is unchanged by a complete run wrapper
of either orientation, in every clipped time interval. -/

set_option autoImplicit false

namespace ContinuousRectangleTilings.ScheduledRunFootprint

open ProjectedArray

variable {A B : HalfOpenLatticeBox 4} {movie normal : Fin 4}
  {M : ℕ+} {bottom top expansion : ℕ} {band : EventInterval}

/-- The original four-dimensional charge in the array quotient vanishes
for every part reserved through a constant-height movie interval. -/
theorem array_charge_zero {P : Finset (Box 4)}
    (R : ScheduledRunFootprint A B movie normal M bottom top expansion band)
    (start : ℤ) (height : ℕ) :
    ProjectedArray.regionChargeToArrayLaurent P M movie
      (finiteRegionCharge P (extrudedRegion movie start height (projectedLatticeBox R.reserve movie).finsetCells)) = 0 := by
  apply ProjectedArray.mappedCharge_extruded_periodicSide M movie (projectedLatticeBox R.reserve movie)
    (fun j => (R.geometry.in_ambient (movie.succAbove j)).2.1) 0
  exact R.periodic_base (movie.succAbove 0) (Fin.succAbove_ne _ _)

/-- Reserving a complete run never introduces a new array term. Its
actual physical box already has a periodic base side. -/
theorem original_array_charge_zero {P : Finset (Box 4)}
    (R : ScheduledRunFootprint A B movie normal M bottom top expansion band)
    (hne : normal ≠ movie) (start : ℤ) (height : ℕ) :
    ProjectedArray.regionChargeToArrayLaurent P M movie
      (finiteRegionCharge P (extrudedRegion movie start height (projectedLatticeBox B movie).finsetCells)) = 0 := by
  obtain he | ⟨j, hj⟩ := Fin.eq_self_or_eq_succAbove movie normal
  · exact False.elim (hne he)
  apply ProjectedArray.mappedCharge_extruded_periodicSide M movie (projectedLatticeBox B movie)
    (fun k => (R.geometry.contains_hole (movie.succAbove k)).2.1) j
  change (M : ℤ) ∣ B.upper (movie.succAbove j) - B.lower (movie.succAbove j)
  rw [← hj, ← R.geometry.normal_exact.1, ← R.geometry.normal_exact.2]
  exact R.periodic_base normal hne

theorem mapped_clippedReserve_charge_zero {P : Finset (Box 4)}
    (R : ScheduledRunFootprint A B movie normal M bottom top expansion band)
    (start : ℤ) (height : ℕ) :
    regionChargeToArrayLaurent P M movie
      (finiteRegionCharge P (R.reserve.finsetCells ∩
        extrudedRegion movie start height (projectedLatticeBox A movie).finsetCells)) = 0 := by
  rw [projectedLatticeBox_clip_as_extruded movie R.reserve _ start height R.geometry.projected_nested.finsetCells_subset]
  exact R.array_charge_zero _ _

theorem mapped_clippedHole_charge_zero {P : Finset (Box 4)}
    (R : ScheduledRunFootprint A B movie normal M bottom top expansion band) (hAxis : normal ≠ movie)
    (start : ℤ) (height : ℕ) :
    regionChargeToArrayLaurent P M movie
      (finiteRegionCharge P (B.finsetCells ∩
        extrudedRegion movie start height (projectedLatticeBox A movie).finsetCells)) = 0 := by
  have hB : (projectedLatticeBox B movie).IsNestedIn (projectedLatticeBox A movie) := by
    intro j
    have h := R.geometry.contains_hole (movie.succAbove j)
    have hg := R.geometry.in_ambient (movie.succAbove j)
    exact ⟨hg.1.trans h.1, h.2.1, h.2.2.trans hg.2.2⟩
  rw [projectedLatticeBox_clip_as_extruded movie B _ start height hB.finsetCells_subset]
  exact R.original_array_charge_zero hAxis _ _

end ContinuousRectangleTilings.ScheduledRunFootprint