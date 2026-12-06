import Theorems.RectangleTilingsPhysicalArrayClosure
import Theorems.RectangleTilingsSpanningDirectionalFiller

/-! The exact exported stream union is invisible in the array quotient. -/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings.ProjectedArray

theorem mappedCharge_box_periodic_side {P : Finset (Box 4)} (M : ℕ+) (movie normal : Fin 4)
    (hNormal : normal ≠ movie) (B : HalfOpenLatticeBox 4)
    (hB : ∀ j, B.lower j ≤ B.upper j)
    (hSide : (M : ℤ) ∣ B.upper normal - B.lower normal) :
    regionChargeToArrayLaurent P M movie (finiteRegionCharge P B.finsetCells) = 0 := by
  let H := (B.upper movie - B.lower movie).toNat
  have hH : B.upper movie = B.lower movie + (H : ℤ) := by
    have h := Int.toNat_of_nonneg (sub_nonneg.mpr (hB movie))
    change (H : ℤ) = B.upper movie - B.lower movie at h
    omega
  have hBox := extrudedBox_projected_eq_of_normal_endpoints B movie (B.lower movie) H rfl hH
  rw [← hBox, ← extrudedRegion_box]
  obtain ⟨j, hj⟩ := Fin.exists_succAbove_eq hNormal
  apply mappedCharge_extruded_periodicSide M movie (projectedLatticeBox B movie)
    (fun j => hB (movie.succAbove j)) j
  simpa only [projectedLatticeBox, Fin.removeNth, hj] using hSide

/-- Mixed normals, signed export clips and arbitrary movie heights are
allowed. Each literal charge vanishes by its own non-movie period. -/
theorem mappedCharge_biUnion_nonmovie_streams {P : Finset (Box 4)} {ι : Type*} (M : ℕ+) (movie : Fin 4)
    (I : Finset ι) (port : ι → HalfOpenLatticeBox 4) (normal : ι → Fin 4)
    (hNormal : ∀ j ∈ I, normal j ≠ movie)
    (hOrder : ∀ j ∈ I, ∀ k, (port j).lower k ≤ (port j).upper k)
    (hPeriod : ∀ j ∈ I, (M : ℤ) ∣ (port j).upper (normal j) - (port j).lower (normal j))
    (hDis : (I : Set ι).PairwiseDisjoint fun j => (port j).finsetCells) :
    regionChargeToArrayLaurent P M movie
      (finiteRegionCharge P (I.biUnion fun j => (port j).finsetCells)) = 0 := by
  have hEq : finiteRegionCharge P (I.biUnion fun j => (port j).finsetCells) =
      ∑ j ∈ I, finiteRegionCharge P (port j).finsetCells := by
    conv_lhs => unfold finiteRegionCharge
    rw [Finset.sum_biUnion hDis]
    rfl
  rw [hEq, map_sum]
  exact Finset.sum_eq_zero (fun j hj => mappedCharge_box_periodic_side M movie (normal j)
    (hNormal j hj) (port j) (hOrder j hj) (hPeriod j hj))

end ContinuousRectangleTilings.ProjectedArray

