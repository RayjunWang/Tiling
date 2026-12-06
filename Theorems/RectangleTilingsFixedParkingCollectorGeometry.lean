import Theorems.RectangleTilingsParkedCollectorCenterFromPositions
import Theorems.RectangleTilingsFixedRunParkingReadiness

/-! Read common collector source geometry from an actual periodic parking
choice. Original normal endpoints and all side widths are literal; only the
transverse positions use the late common guard. -/

set_option autoImplicit false
set_option maxHeartbeats 5500000
noncomputable section
namespace ContinuousRectangleTilings
open scoped Classical

theorem HalfOpenLatticeBox.one_far_endpoint_of_bounded_width {d : ℕ}
    (A R : HalfOpenLatticeBox d) (j : Fin d) (bound guard : ℕ)
    (hNest : R.IsNestedIn A) (hWidth : R.upper j - R.lower j ≤ (bound : ℤ))
    (hAmbient : ((bound + guard + guard : ℕ) : ℤ) ≤ A.upper j - A.lower j) :
    (guard : ℤ) ≤ R.lower j - A.lower j ∨ (guard : ℤ) ≤ A.upper j - R.upper j := by
  have hn := hNest j
  push_cast at hAmbient
  omega

namespace FixedRunParking

variable {ι κ : Type} {M : ℕ+} {movie : Fin 4} {A : HalfOpenLatticeBox 3}
  {I : Finset ι} {source : ι → PeriodicMovieClip M movie} {J : Finset κ}
  {obstacle : κ → HalfOpenLatticeBox 3} {gap margin : ℕ}

theorem parked_normal_endpoints (R : FixedRunParking M movie A I source J obstacle gap margin)
    (p : ι) (hp : p ∈ I) :
    (R.parked p).footprint.lower (R.parked p).normal = (source p).footprint.lower (source p).normal ∧
    (R.parked p).footprint.upper (R.parked p).normal = (source p).footprint.upper (source p).normal := by
  constructor
  · change R.shift p (source p).normal + (source p).footprint.lower (source p).normal = _
    rw [R.normal_fixed p hp, zero_add]
  · change R.shift p (source p).normal + (source p).footprint.upper (source p).normal = _
    rw [R.normal_fixed p hp, zero_add]

theorem parked_normal_positive (R : FixedRunParking M movie A I source J obstacle gap margin)
    (hPositive : ∀ p ∈ I, (source p).footprint.lower (source p).normal <
      (source p).footprint.upper (source p).normal) :
    ∀ p ∈ I, (R.parked p).footprint.lower (R.parked p).normal <
      (R.parked p).footprint.upper (R.parked p).normal := by
  intro p hp
  rw [(R.parked_normal_endpoints p hp).1, (R.parked_normal_endpoints p hp).2]
  exact hPositive p hp

theorem parked_early_normal_walls (R : FixedRunParking M movie A I source J obstacle gap margin)
    (floor : ℕ)
    (hWall : ∀ p ∈ I,
      ((source p).footprint.lower (source p).normal = A.lower (source p).normal ∨
        (floor : ℤ) ≤ (source p).footprint.lower (source p).normal - A.lower (source p).normal) ∧
      ((source p).footprint.upper (source p).normal = A.upper (source p).normal ∨
        (floor : ℤ) ≤ A.upper (source p).normal - (source p).footprint.upper (source p).normal)) :
    ∀ p ∈ I,
      ((R.parked p).footprint.lower (R.parked p).normal = A.lower (R.parked p).normal ∨
        (floor : ℤ) ≤ (R.parked p).footprint.lower (R.parked p).normal - A.lower (R.parked p).normal) ∧
      ((R.parked p).footprint.upper (R.parked p).normal = A.upper (R.parked p).normal ∨
        (floor : ℤ) ≤ A.upper (R.parked p).normal - (R.parked p).footprint.upper (R.parked p).normal) := by
  intro p hp
  rw [(R.parked_normal_endpoints p hp).1, (R.parked_normal_endpoints p hp).2]
  exact hWall p hp

theorem parked_far_normal (R : FixedRunParking M movie A I source J obstacle gap margin)
    (guard : ℕ)
    (hFar : ∀ p ∈ I,
      (guard : ℤ) ≤ (source p).footprint.lower (source p).normal - A.lower (source p).normal ∨
      (guard : ℤ) ≤ A.upper (source p).normal - (source p).footprint.upper (source p).normal) :
    ∀ p ∈ I,
      (guard : ℤ) ≤ (R.parked p).footprint.lower (R.parked p).normal - A.lower (R.parked p).normal ∨
      (guard : ℤ) ≤ A.upper (R.parked p).normal - (R.parked p).footprint.upper (R.parked p).normal := by
  intro p hp
  rw [(R.parked_normal_endpoints p hp).1, (R.parked_normal_endpoints p hp).2]
  exact hFar p hp

theorem parked_far_normal_of_bounded_source (R : FixedRunParking M movie A I source J obstacle gap margin)
    (bound guard : ℕ)
    (hWidth : ∀ p ∈ I, (source p).footprint.upper (source p).normal -
      (source p).footprint.lower (source p).normal ≤ (bound : ℤ))
    (hAmbient : ∀ j, ((bound + guard + guard : ℕ) : ℤ) ≤ A.upper j - A.lower j) :
    ∀ p ∈ I,
      (guard : ℤ) ≤ (R.parked p).footprint.lower (R.parked p).normal - A.lower (R.parked p).normal ∨
      (guard : ℤ) ≤ A.upper (R.parked p).normal - (R.parked p).footprint.upper (R.parked p).normal := by
  intro p hp
  apply HalfOpenLatticeBox.one_far_endpoint_of_bounded_width A (R.parked p).footprint (R.parked p).normal bound guard
    (R.nested p hp) _ (hAmbient _)
  rw [R.parked_width]
  exact hWidth p hp

theorem parked_short_walls (R : FixedRunParking M movie A I source J obstacle gap margin)
    (guard : ℕ) (hGuard : guard ≤ margin) :
    ∀ p ∈ I, ∀ j ≠ (R.parked p).normal,
      (guard : ℤ) ≤ (R.parked p).footprint.lower j - A.lower j ∧
      (guard : ℤ) ≤ A.upper j - (R.parked p).footprint.upper j := by
  intro p hp j hj
  have h := R.transverse_margin p hp j hj
  change A.lower j + (margin : ℤ) ≤ (R.parked p).footprint.lower j ∧
    (R.parked p).footprint.upper j + (margin : ℤ) ≤ A.upper j at h
  have hg := Int.ofNat_le.mpr hGuard
  omega

theorem parked_pair_guard (R : FixedRunParking M movie A I source J obstacle gap margin)
    (guard : ℕ) (hGuard : guard ≤ gap) :
    (I : Set ι).Pairwise fun p q => (R.parked p).footprint.SeparatedBy (R.parked q).footprint (guard : ℤ) := by
  intro p hp q hq hne
  exact (R.separated hp hq hne).lower_gap (Int.ofNat_le.mpr hGuard)

theorem parked_obstacle_guard (R : FixedRunParking M movie A I source J obstacle gap margin)
    (guard : ℕ) (hGuard : guard ≤ gap) :
    ∀ p ∈ I, ∀ q ∈ J, (R.parked p).footprint.SeparatedBy (obstacle q) (guard : ℤ) := by
  intro p hp q hq
  exact (R.clears_obstacles p hp q hq).lower_gap (Int.ofNat_le.mpr hGuard)

end FixedRunParking
end ContinuousRectangleTilings
