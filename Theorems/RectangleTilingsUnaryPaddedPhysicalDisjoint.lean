import Theorems.RectangleTilingsUnaryContinuingRodLayout
import Theorems.RectangleTilingsForeignPaddingSeparation

/-! The padded stationary rods avoid every original physical cell
covered by the guarded obstacle registry, including cells in the
clipped normal caps. -/

set_option autoImplicit false
set_option maxHeartbeats 2300000
noncomputable section

namespace ContinuousRectangleTilings.FixedRunParking

open scoped Classical

theorem unary_padded_disjoint_physical {ι κ : Type} {M : ℕ+} {movie : Fin 4}
    {ambient : HalfOpenLatticeBox 3} {I : Finset ι} {source : ι → PeriodicMovieClip M movie}
    {J : Finset κ} {obstacle : κ → HalfOpenLatticeBox 3} {gap margin : ℕ}
    (R : FixedRunParking M movie ambient I source J obstacle gap margin)
    (p : ι) (E : ι → HalfOpenLatticeBox 3) (growth : ℕ) (hGap : 1 + growth ≤ gap)
    (active : Finset κ) (hActive : active ⊆ J)
    (hObstacle : ∀ q ∈ I, ∀ j ∈ active,
      (source q).footprint.SeparatedBy (obstacle j) ((1 + growth : ℕ) : ℤ))
    (hGrowth : ∀ q ∈ I.erase p, ∀ j,
      (R.state (unaryOrder I) (unaryOrder I p) q).footprint.lower j - (E q).lower j < (growth : ℤ) ∧
      (E q).upper j - (R.state (unaryOrder I) (unaryOrder I p) q).footprint.upper j < (growth : ℤ))
    (physical : Finset (Site 3)) (hCovered : physical ⊆ active.biUnion fun j => (obstacle j).finsetCells) :
    Disjoint physical ((I.erase p).biUnion fun q => (E q).finsetCells) := by
  have hGapZ : ((1 + growth : ℕ) : ℤ) ≤ (gap : ℤ) := Int.ofNat_le.mpr hGap
  have initial (q : ι) (hq : q ∈ I) (j : κ) (hj : j ∈ active) :
      (R.state (unaryOrder I) (unaryOrder I p) q).footprint.SeparatedBy (obstacle j)
        ((1 + growth : ℕ) : ℤ) := by
    by_cases h : unaryOrder I q < unaryOrder I p
    · simpa only [state, if_pos h] using (R.clears_obstacles q hq j (hActive hj)).lower_gap hGapZ
    · simpa only [state, if_neg h] using hObstacle q hq j hj
  apply Finset.disjoint_left.mpr
  intro u hu hv
  obtain ⟨j, hj, hu⟩ := Finset.mem_biUnion.mp (hCovered hu)
  obtain ⟨q, hq, hv⟩ := Finset.mem_biUnion.mp hv
  have hGuard : (E q).SeparatedBy (obstacle j) 1 := by
    apply HalfOpenLatticeBox.SeparatedBy.of_bounded_expansions (budgetB := (growth : ℤ)) (budgetC := 0)
    · simpa only [Nat.cast_add, Nat.cast_one, add_zero] using initial q (Finset.mem_erase.mp hq).2 j hj
    · exact fun k => ⟨(hGrowth q hq k).1.le, (hGrowth q hq k).2.le⟩
    · intro k
      simp
  exact Finset.disjoint_left.mp (hGuard.disjoint_finsetCells (by decide : (0 : ℤ) ≤ 1)) hv hu

end ContinuousRectangleTilings.FixedRunParking
