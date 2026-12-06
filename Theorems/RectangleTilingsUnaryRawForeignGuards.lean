import Theorems.RectangleTilingsUnaryPhaseForeignRegistry
import Theorems.RectangleTilingsUnaryParkingOrder
import Theorems.RectangleTilingsForeignPaddingSeparation

/-! The original parking guards survive the bounded continuing
enlargement, uniformly at each literal move. -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section

namespace ContinuousRectangleTilings.FixedRunParking

open scoped Classical

variable {ι κ : Type} {M : ℕ+} {movie : Fin 4}
  {ambient : HalfOpenLatticeBox 3} {I : Finset ι} {source : ι → PeriodicMovieClip M movie}
  {J : Finset κ} {obstacle : κ → HalfOpenLatticeBox 3} {gap margin : ℕ}

theorem unary_raw_foreign_guards (R : FixedRunParking M movie ambient I source J obstacle gap margin)
    (p : ↥I) (E : ι → HalfOpenLatticeBox 3) (active : Finset κ) (hActive : active ⊆ J)
    (growth : ℕ) (guard : ℤ) (hGap : guard + (growth : ℤ) ≤ (gap : ℤ))
    (hSourcePair : (I : Set ι).Pairwise fun p q =>
      (source p).footprint.SeparatedBy (source q).footprint (guard + (growth : ℤ)))
    (hSourceOld : ∀ p ∈ I, ∀ j ∈ J,
      (source p).footprint.SeparatedBy (obstacle j) (guard + (growth : ℤ))) :
    let live := I.erase p.val
    let old := fun q => (R.state (unaryOrder I) (unaryOrder I p.val) q).footprint
    let ends := fun b : Bool => if b then (R.parked p.val).footprint else (source p.val).footprint
    (∀ q ∈ live, ∀ j, (old q).lower j - (E q).lower j < (growth : ℤ) ∧
      (E q).upper j - (old q).upper j < (growth : ℤ)) →
    (∀ i ∈ active, ∀ q ∈ live, (obstacle i).SeparatedBy (E q) guard) ∧
    (∀ i ∈ active, ∀ b : Bool, (obstacle i).SeparatedBy (ends b) guard) := by
  intro live old ends hE
  have hs := (R.unary_state_guards hGap hSourcePair hSourceOld (unaryOrder I p.val)).2
  have hg : guard ≤ guard + (growth : ℤ) := by
    have h := Int.natCast_nonneg growth
    omega
  refine ⟨?_, ?_⟩
  · intro i hi q hq
    have h := (hs q (Finset.mem_of_mem_erase hq) i (hActive hi)).symm
    apply HalfOpenLatticeBox.SeparatedBy.of_bounded_expansions (budgetB := 0) (budgetC := (growth : ℤ))
      (by simpa only [add_zero] using h) (fun _ => ⟨sub_self _ |>.le, sub_self _ |>.le⟩)
    exact fun j => ⟨(hE q hq j).1.le, (hE q hq j).2.le⟩
  · intro i hi b
    cases b
    · exact (hSourceOld p.val p.property i (hActive hi)).symm.weaken_gap hg
    · exact (R.clears_obstacles p.val p.property i (hActive hi)).symm.weaken_gap (hg.trans hGap)

end ContinuousRectangleTilings.FixedRunParking

