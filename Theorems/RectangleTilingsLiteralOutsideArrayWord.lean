import Theorems.RectangleTilingsLiteralFreeIntervalBalance
import Theorems.RectangleTilingsLiteralMovieParameters

/-! Derive actual placed-array balance from the original physical movie. -/

set_option autoImplicit false
set_option maxHeartbeats 2200000
noncomputable section

namespace ContinuousRectangleTilings.ProjectedArray

open scoped Classical

variable {P : Finset (Box 4)} {movie : Fin 4} {scale : ℕ}

/-- The array word comparison follows from the original physical zero
charge and the actual stationary free interval. The two outside stages
retain the literal clipped physical holes and their real outgoing ports. -/
theorem literalFreeInterval_array_charge_eq {ι : Type*} (M : ℕ+)
    (ambient : HalfOpenLatticeBox 4) (I : Finset ι) (hole : ι → HalfOpenLatticeBox 4)
    (lo : ℤ) (length leftHeight rightHeight : ℕ) (J : Finset ι)
    (hJ : J ⊆ I) (hLength : 0 < length) (hPeriod : (M : ℕ) ∣ length)
    (hLeftEnd : ambient.lower movie + (leftHeight : ℤ) = lo)
    (hRightEnd : lo + (length : ℤ) + (rightHeight : ℤ) = ambient.upper movie)
    (hPhase : lo ≡ ambient.lower movie [ZMOD (M : ℤ)])
    (hFixed : ∀ p ∈ I, ∀ z : ℤ, lo ≤ z → z < lo + (length : ℤ) →
      (((hole p).lower movie ≤ z ∧ z < (hole p).upper movie) ↔ p ∈ J))
    (hZero : finiteRegionCharge P (ambient.finsetCells \ I.biUnion (fun p => (hole p).finsetCells)) = 0)
    (A B : ArrayBoundary P movie scale) (openPorts capPorts : Finset (Site 4))
    (hA : PositiveArrayStage (projectedLatticeBox ambient movie).finsetCells
      (ArrayBoundary.empty P movie scale) A
      ((I.biUnion (fun p => (hole p).finsetCells) ∩
        extrudedRegion movie (ambient.lower movie) leftHeight (projectedLatticeBox ambient movie).finsetCells) ∪ openPorts)
      (ambient.lower movie) leftHeight)
    (hB : PositiveArrayStage (projectedLatticeBox ambient movie).finsetCells
      B (ArrayBoundary.empty P movie scale)
      ((I.biUnion (fun p => (hole p).finsetCells) ∩
        extrudedRegion movie (lo + (length : ℤ)) rightHeight (projectedLatticeBox ambient movie).finsetCells) ∪ capPorts)
      (lo + (length : ℤ)) rightHeight)
    (hM : ∀ R ∈ P, (R movie : ℕ) ∣ (M : ℕ))
    (hDisA : Disjoint (I.biUnion (fun p => (hole p).finsetCells) ∩
        extrudedRegion movie (ambient.lower movie) leftHeight (projectedLatticeBox ambient movie).finsetCells) openPorts)
    (hDisB : Disjoint (I.biUnion (fun p => (hole p).finsetCells) ∩
        extrudedRegion movie (lo + (length : ℤ)) rightHeight (projectedLatticeBox ambient movie).finsetCells) capPorts)
    (hPorts : regionChargeToArrayLaurent P M movie (finiteRegionCharge P openPorts) = 0)
    (hCapPorts : regionChargeToArrayLaurent P M movie (finiteRegionCharge P capPorts) = 0) :
    regionChargeToArrayLaurent P M movie (finiteRegionCharge P (A.below (ambient.lower movie))) =
      regionChargeToArrayLaurent P M movie (finiteRegionCharge P (B.below (lo + (length : ℤ)))) := by
  have hLo : ambient.lower movie ≤ lo := by omega
  have hHi : lo + (length : ℤ) ≤ ambient.upper movie := by omega
  have hLH : (lo - ambient.lower movie).toNat = leftHeight := by
    rw [show lo - ambient.lower movie = (leftHeight : ℤ) by omega]
    exact Int.toNat_natCast _
  have hRH : (ambient.upper movie - (lo + (length : ℤ))).toNat = rightHeight := by
    rw [show ambient.upper movie - (lo + (length : ℤ)) = (rightHeight : ℤ) by omega]
    exact Int.toNat_natCast _
  have hRaw := literalFreeInterval_outer_balance ambient I hole movie lo length J hJ hLength
    ⟨hLo, hHi⟩ hFixed hZero (fun R hR => (hM R hR).trans hPeriod)
  dsimp only at hRaw
  rw [hLH, hRH] at hRaw
  have hRead (U physical : Finset (Site 4)) : U \ (physical ∩ U) = U \ physical := by
    ext u
    simp only [Finset.mem_sdiff, Finset.mem_inter]
    tauto
  have hLeftPeriod : (M : ℕ) ∣ leftHeight := by
    apply Int.natCast_dvd_natCast.mp
    rw [show (leftHeight : ℤ) = lo - ambient.lower movie by omega]
    exact Int.modEq_iff_dvd.mp hPhase.symm
  apply PositiveArrayStage.cap_balance_from_stages M (ambient.lower movie) (lo + (length : ℤ)) leftHeight rightHeight
    _ _ openPorts capPorts hA hB hM hLeftPeriod hDisA hDisB hPorts hCapPorts
  rw [hRead, hRead]
  exact hRaw

end ContinuousRectangleTilings.ProjectedArray
