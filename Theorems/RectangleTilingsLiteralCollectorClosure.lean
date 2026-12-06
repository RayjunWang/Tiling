import Theorems.RectangleTilingsLiteralMovieFinish
import Theorems.RectangleTilingsLiteralFreeIntervalBalance

/-! Transfer the total charge to the actual collector prefixes before filling its exterior. -/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

/-- The complete unprocessed collector block has zero original charge.
Once everything outside it except the straight stream tails has been
tiled, the actual inward prefixes in that block are charge-neutral. -/
theorem collectorPortCharge_of_outside_tiling {P : Finset (Box 4)}
    (whole finished tails collector prefixes : Finset (Site 4))
    (hCover : (finished ∪ tails) ∪ collector = whole)
    (hDisOutside : Disjoint finished tails)
    (hDisCollector : Disjoint (finished ∪ tails) collector)
    (hDisJoin : Disjoint tails prefixes)
    (hWhole : finiteRegionCharge P whole = 0)
    (hCollector : finiteRegionCharge P collector = 0)
    (hFinished : FiniteRegionTiling P finished)
    (hJoins : FiniteRegionTiling P (tails ∪ prefixes)) :
    finiteRegionCharge P prefixes = 0 := by
  have hTail : finiteRegionCharge P tails = 0 := by
    rw [← hCover, finiteRegionCharge_union _ _ _ hDisCollector,
      finiteRegionCharge_union _ _ _ hDisOutside, hCollector, hFinished.charge_eq_zero,
      zero_add, add_zero] at hWhole
    exact hWhole
  have h := hJoins.charge_eq_zero
  rw [finiteRegionCharge_union _ _ _ hDisJoin, hTail, zero_add] at h
  exact h

/-- The still-unprocessed part of a fixed-inventory phase region is
neutral whenever its base complement is neutral in the movie projection. -/
theorem stationaryCollectorInterval_charge_zero {P : Finset (Box 4)}
    (movie : Fin 4) (start : ℤ) (length : ℕ) (base physical : Finset (Site 3))
    (hPeriod : ∀ R ∈ P, (R movie : ℕ) ∣ length)
    (hZero : finiteRegionCharge (deleteAxisPalette P movie) (base \ physical) = 0) :
    finiteRegionCharge P (extrudedRegion movie start length base \ extrudedRegion movie start length physical) = 0 := by
  have hCells : extrudedRegion movie start length base \ extrudedRegion movie start length physical =
      extrudedRegion movie start length (base \ physical) := by
    ext u
    simp only [Finset.mem_sdiff, mem_extrudedRegion]
    tauto
  rw [hCells]
  exact finiteRegionCharge_extruded_zero_of_projected_zero P movie start length hPeriod _ hZero

/-- Exact final tiling when the pre-collector outside and its disjoint
open tails have already been assembled. The joins fill both sides of
the cut, and the phase processor fills the complement inside it. -/
theorem finish_literalCollector {P : Finset (Box 4)}
    (whole outside tails collector prefixes : Finset (Site 4))
    (hCover : outside ∪ collector = whole)
    (hDis : Disjoint outside collector)
    (hTails : tails ⊆ outside) (hPrefixes : prefixes ⊆ collector)
    (hOutside : FiniteRegionTiling P (outside \ tails))
    (hCore : FiniteRegionTiling P (collector \ prefixes))
    (hJoins : FiniteRegionTiling P (tails ∪ prefixes)) :
    FiniteRegionTiling P whole := by
  rw [← hCover]
  have h := FiniteRegionTiling.join_disjoint_stageCuts outside collector ∅ ∅ tails prefixes
    hDis (Finset.empty_subset _) (Finset.empty_subset _) hTails hPrefixes
    (Finset.disjoint_empty_right _) (Finset.disjoint_empty_right _)
    (by simpa only [Finset.empty_union] using hOutside)
    (by simpa only [Finset.empty_union] using hCore) hJoins
  simpa only [Finset.empty_union, Finset.sdiff_empty] using h

end ContinuousRectangleTilings
