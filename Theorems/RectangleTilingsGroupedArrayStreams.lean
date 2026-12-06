import Theorems.RectangleTilingsFatPartitionGaps

/-! The neutral movie rows emit literal forward and backward stream boxes. -/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings.ProjectedArray.GroupedArrayTopExports

variable {P : Finset (Box 4)} {M : ℕ+} {movie : Fin 4} {upper bound : ℕ}
variable {cut top : ℤ} {upperBase : Finset (Site 3)}

def normal (R : GroupedArrayTopExports P M movie upper bound cut top upperBase) (j : Fin R.cover.count) : Fin 4 :=
  movie.succAbove (R.cover.normal j)

theorem normal_ne_movie (R : GroupedArrayTopExports P M movie upper bound cut top upperBase)
    (j : Fin R.cover.count) : R.normal j ≠ movie := Fin.succAbove_ne _ _

theorem normal_period (R : GroupedArrayTopExports P M movie upper bound cut top upperBase)
    (j : Fin R.cover.count) :
    (M : ℤ) ∣ (R.box j).upper (R.normal j) - (R.box j).lower (R.normal j) := by
  obtain ⟨hl, hu, _, _⟩ := R.support j
  change (R.box j).lower (R.normal j) = _ at hl
  change (R.box j).upper (R.normal j) = _ at hu
  rw [hl, hu]
  exact (R.cover.geometry j).supportPeriod

theorem box_ordered (R : GroupedArrayTopExports P M movie upper bound cut top upperBase)
    (j : Fin R.cover.count) (k : Fin 4) : (R.box j).lower k ≤ (R.box j).upper k := by
  obtain ⟨hl, hu, _, hWidth⟩ := R.support j
  by_cases h : k = R.normal j
  · subst k
    change (R.box j).lower (R.normal j) = _ at hl
    change (R.box j).upper (R.normal j) = _ at hu
    rw [hl, hu]
    exact (R.cover.geometry j).supportPositive.le
  · exact sub_nonneg.mp (hWidth k h).1.le

theorem mappedCharge_eq_zero (R : GroupedArrayTopExports P M movie upper bound cut top upperBase) :
    regionChargeToArrayLaurent P M movie (finiteRegionCharge P R.region) = 0 := by
  exact mappedCharge_biUnion_nonmovie_streams M movie Finset.univ R.box R.normal
    (fun j _ => R.normal_ne_movie j) (fun j _ => R.box_ordered j)
    (fun j _ => R.normal_period j) (fun {_} _ {_} _ h => R.disjoint h)

theorem reflect_box_union (R : GroupedArrayTopExports P M movie upper bound cut top upperBase) (c : ℤ) :
    reflectRegion movie c R.region =
      (Finset.univ : Finset (Fin R.cover.count)).biUnion (fun j => ((R.box j).reflect movie c).finsetCells) := by
  rw [GroupedArrayTopExports.region, reflectRegion_biUnion]
  exact Finset.biUnion_congr rfl (fun j _ => reflectRegion_box (R.box j) movie c)

theorem reflect_box_movie_lower (R : GroupedArrayTopExports P M movie upper bound cut top upperBase)
    (c : ℤ) (j : Fin R.cover.count) : ((R.box j).reflect movie c).lower movie = c - top := by
  simp [HalfOpenLatticeBox.reflect, (R.support j).2.2.1]

theorem reflect_box_normal_period (R : GroupedArrayTopExports P M movie upper bound cut top upperBase)
    (c : ℤ) (j : Fin R.cover.count) :
    (M : ℤ) ∣ ((R.box j).reflect movie c).upper (R.normal j) -
      ((R.box j).reflect movie c).lower (R.normal j) := by
  simpa only [HalfOpenLatticeBox.reflect, Function.update_of_ne (R.normal_ne_movie j)] using R.normal_period j

theorem reflect_mappedCharge_eq_zero (R : GroupedArrayTopExports P M movie upper bound cut top upperBase)
    (c : ℤ) : regionChargeToArrayLaurent P M movie (finiteRegionCharge P (reflectRegion movie c R.region)) = 0 := by
  rw [R.reflect_box_union]
  apply mappedCharge_biUnion_nonmovie_streams M movie Finset.univ
    (fun j => (R.box j).reflect movie c) R.normal
  · exact fun j _ => R.normal_ne_movie j
  · intro j _ k
    by_cases h : k = movie
    · subst k
      have hh := R.box_ordered j movie
      simp only [HalfOpenLatticeBox.reflect, Function.update_self]
      omega
    · simpa only [HalfOpenLatticeBox.reflect, Function.update_of_ne h] using R.box_ordered j k
  · exact fun j _ => R.reflect_box_normal_period c j
  · intro j _ k _ h
    change Disjoint ((R.box j).reflect movie c).finsetCells ((R.box k).reflect movie c).finsetCells
    rw [← reflectRegion_box, ← reflectRegion_box]
    exact reflectRegion_disjoint movie c (R.disjoint h)

end ContinuousRectangleTilings.ProjectedArray.GroupedArrayTopExports

