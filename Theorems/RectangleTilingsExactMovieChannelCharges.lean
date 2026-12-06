import Theorems.RectangleTilingsScheduledRunArrayCharge
import Theorems.RectangleTilingsLiteralMovieClipReadback

/-! Every literal stream contributes zero to the array comparison,
including each cut through a stationary parked lane. -/

set_option autoImplicit false

namespace ContinuousRectangleTilings

open ProjectedArray

namespace PeriodicMovieClip

variable {P : Finset (Box 4)} {M : ℕ+} {movie : Fin 4}

theorem mapped_movieCells_charge_zero (C : PeriodicMovieClip M movie) :
    regionChargeToArrayLaurent P M movie (finiteRegionCharge P C.movieCells) = 0 :=
  mappedCharge_extruded_periodicSide M movie C.footprint C.ordered C.normal C.periodic C.start C.width

theorem mapped_clipped_charge_zero (C : PeriodicMovieClip M movie) (base : Finset (Site 3))
    (hBase : C.footprint.finsetCells ⊆ base) (start : ℤ) (height : ℕ) :
    regionChargeToArrayLaurent P M movie
      (finiteRegionCharge P (C.box.finsetCells ∩ extrudedRegion movie start height base)) = 0 := by
  have hProj : projectedLatticeBox C.box movie = C.footprint := by
    apply HalfOpenLatticeBox.ext <;> funext j
    · exact extrudedBox_transverse_lower movie C.start C.width C.footprint j
    · exact extrudedBox_transverse_upper movie C.start C.width C.footprint j
  have hBase' : (projectedLatticeBox C.box movie).finsetCells ⊆ base := hProj.symm ▸ hBase
  rw [projectedLatticeBox_clip_as_extruded movie C.box base start height hBase', hProj]
  exact mappedCharge_extruded_periodicSide M movie C.footprint C.ordered C.normal C.periodic _ _

theorem mapped_charge_biUnion_of_movieClips {ι : Type*}
    (I : Finset ι) (C : ι → PeriodicMovieClip M movie)
    (hApart : (I : Set ι).PairwiseDisjoint fun p => (C p).movieCells) :
    regionChargeToArrayLaurent P M movie
      (finiteRegionCharge P (I.biUnion fun p => (C p).movieCells)) = 0 := by
  have hSum : finiteRegionCharge P (I.biUnion fun p => (C p).movieCells) =
      ∑ p ∈ I, finiteRegionCharge P (C p).movieCells := by
    unfold finiteRegionCharge
    exact Finset.sum_biUnion hApart
  rw [hSum, map_sum]
  exact Finset.sum_eq_zero (fun p _ => (C p).mapped_movieCells_charge_zero)

end PeriodicMovieClip

namespace ProjectedArray.LiteralMoviePorts

variable {P : Finset (Box 4)} {M : ℕ+} {movie : Fin 4} {face : ℤ}
  {upper bound : ℕ} {forward : Bool} {ports : Finset (Site 4)}

theorem mapped_literal_charge_zero (S : LiteralMoviePorts M movie face upper bound forward ports) :
    regionChargeToArrayLaurent P M movie (finiteRegionCharge P ports) = 0 := by
  rw [← S.asPeriodicMovieClip_cover]
  exact PeriodicMovieClip.mapped_charge_biUnion_of_movieClips Finset.univ S.asPeriodicMovieClip
    (by intro p _ q _ hn; simpa only [S.asPeriodicMovieClip_cells] using S.disjoint hn)

end ProjectedArray.LiteralMoviePorts

end ContinuousRectangleTilings
