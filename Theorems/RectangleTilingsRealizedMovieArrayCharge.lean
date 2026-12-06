import Theorems.RectangleTilingsRunFootprintArrayCharge
import Theorems.RectangleTilingsRealizedPhysicalGeometry

/-! An actual run wrapper leaves both original and wrapped array
charges equal in every clipped interval. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace ContinuousRectangleTilings.ScheduledMovieRealization

open ProjectedArray
open scoped BigOperators

variable {ι : Type} [DecidableEq ι] {P : Finset (Box 4)} {A : HalfOpenLatticeBox 4}
  {I : Finset ι} {B : ι → HalfOpenLatticeBox 4} {movie : Fin 4} {M : ℕ+}
  {kind : ι → DirectionalHoleKind movie}
  {bottom top length gap countBound maxWidth oldExpansion oldA oldK : ℕ}
  {S : ScheduledDirectionalMovie P A I B movie M kind bottom top length gap countBound maxWidth oldExpansion oldA oldK}
  (R : ScheduledMovieRealization S)

private theorem mapped_clipped_charge_congr {C : Type} [NonAssocSemiring C]
    (Q : RectangleChargeRing P →+* C)
    (J : Finset ι) (X Y : ι → Finset (Site 4)) (slab : Finset (Site 4))
    (hx : (J : Set ι).PairwiseDisjoint X) (hy : (J : Set ι).PairwiseDisjoint Y)
    (he : ∀ p ∈ J, Q (finiteRegionCharge P (X p ∩ slab)) = Q (finiteRegionCharge P (Y p ∩ slab))) :
    Q (finiteRegionCharge P (J.biUnion X ∩ slab)) = Q (finiteRegionCharge P (J.biUnion Y ∩ slab)) := by
  have split (F : ι → Finset (Site 4)) :
      J.biUnion F ∩ slab = J.biUnion (fun p => F p ∩ slab) := by
    ext u
    simp only [Finset.mem_biUnion, Finset.mem_inter]
    aesop
  have hsum (F : ι → Finset (Site 4)) (hf : (J : Set ι).PairwiseDisjoint F) :
      finiteRegionCharge P (J.biUnion (fun p => F p ∩ slab)) =
        ∑ p ∈ J, finiteRegionCharge P (F p ∩ slab) := by
    unfold finiteRegionCharge
    exact Finset.sum_biUnion (fun _ hp _ hq hn =>
      (hf hp hq hn).mono Finset.inter_subset_left Finset.inter_subset_left)
  rw [split X, split Y, hsum X hx, hsum Y hy, map_sum, map_sum]
  exact Finset.sum_congr rfl he

theorem mapped_clippedPhysical_charge_eq
    (hRaw : (I : Set ι).PairwiseDisjoint fun p => (B p).finsetCells)
    (start : ℤ) (height : ℕ) :
    let slab := extrudedRegion movie start height (projectedLatticeBox A movie).finsetCells
    regionChargeToArrayLaurent P M movie (finiteRegionCharge P (R.wrappedPhysical ∩ slab)) =
      regionChargeToArrayLaurent P M movie (finiteRegionCharge P (R.rawPhysical ∩ slab)) := by
  intro slab
  change regionChargeToArrayLaurent P M movie
      (finiteRegionCharge P (I.biUnion (fun p => (R.physicalBox p).finsetCells) ∩ slab)) =
    regionChargeToArrayLaurent P M movie (finiteRegionCharge P (I.biUnion (fun p => (B p).finsetCells) ∩ slab))
  refine mapped_clipped_charge_congr (P := P) (regionChargeToArrayLaurent P M movie) I
    (fun p => (R.physicalBox p).finsetCells) (fun p => (B p).finsetCells) slab (R.physicalBox_pairwise hRaw) hRaw ?_
  intro p hp
  change regionChargeToArrayLaurent P M movie (finiteRegionCharge P ((R.physicalBox p).finsetCells ∩ slab)) =
    regionChargeToArrayLaurent P M movie (finiteRegionCharge P ((B p).finsetCells ∩ slab))
  cases hr : (kind p).isBaseRun
  · rw [R.physicalBox_eq_native p hr]
  · let q : PhysicalRunIndex I kind := ⟨p, hp, hr⟩
    have he : R.physicalBox p = (R.runFootprint q).reserve := dif_pos ⟨hp, hr⟩
    rw [he, (R.runFootprint q).mapped_clippedReserve_charge_zero start height]
    exact ((R.runFootprint q).mapped_clippedHole_charge_zero (physicalRunAxis q).property start height).symm

theorem mapped_puncturedWrapped_charge_eq
    (hRaw : (I : Set ι).PairwiseDisjoint fun p => (B p).finsetCells)
    (start : ℤ) (height : ℕ) :
    let slab := extrudedRegion movie start height (projectedLatticeBox A movie).finsetCells
    regionChargeToArrayLaurent P M movie (finiteRegionCharge P (slab \ (R.wrappedPhysical ∩ slab))) =
      regionChargeToArrayLaurent P M movie (finiteRegionCharge P (slab \ (R.rawPhysical ∩ slab))) := by
  intro slab
  rw [finiteRegionCharge_sdiff_of_subset _ _ _ Finset.inter_subset_right,
    finiteRegionCharge_sdiff_of_subset _ _ _ Finset.inter_subset_right, map_sub, map_sub,
    R.mapped_clippedPhysical_charge_eq hRaw start height]

end ContinuousRectangleTilings.ScheduledMovieRealization
