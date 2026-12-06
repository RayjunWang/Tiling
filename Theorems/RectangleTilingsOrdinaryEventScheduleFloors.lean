import Theorems.RectangleTilingsOrdinaryEventLateGeometry

/-! Spatial floors independent of the realized ordinary band and history. -/

set_option autoImplicit false
set_option maxHeartbeats 2200000
noncomputable section

namespace ContinuousRectangleTilings.LiteralCohortTags

open RectilinearNetworkSkeleton

/-- After the early aperture, source counts, and late mesh are fixed,
all native-versus-history tests have uniform numerical floors. The
physical source gap is chosen after the native radius; it is distinct
from the fixed gap used inside one native packet. -/
theorem exists_ordinaryEventScheduleFloors
    (M : ℕ+) (scale packetGap radiusBound bandBound bottom top mesh fat
      reach expansion laneWidth stationMinimum combAtlas stationaryGuard : ℕ) :
    ∃ physicalNativeGap physicalClearanceFloor sizeFloor : ℕ,
      0 < physicalNativeGap ∧ 0 < sizeFloor ∧
    let grow := max (4 * mesh) (reach + 2 * mesh)
    let inset := fat + 4 * mesh
    ∀ radius width G : ℕ, radius ≤ radiusBound → width ≤ bandBound → physicalClearanceFloor ≤ G →
      radius + 2 * mesh + 1 + stationaryGuard ≤ physicalNativeGap ∧
      2 * (radius + 2 * mesh) + 1 ≤ G ∧
      radius + 4 * mesh ≤ G ∧
      radius + 2 * mesh + inset ≤ G ∧
      2 * (scale * (M : ℕ) + packetGap) + 2 * (radius + 2 * mesh) ≤ G ∧
      max 1 stationaryGuard + 2 * (radius + 2 * mesh) ≤ G ∧
      width + bottom + top ≤ G ∧
      max stationMinimum (4 * mesh) + expansion ≤ G ∧
      1 + grow + grow + expansion + expansion ≤ G ∧
      physicalNativeGap + grow + expansion ≤ G ∧
      ∀ (A : HalfOpenLatticeBox 3), (∀ j, (sizeFloor : ℤ) ≤ A.upper j - A.lower j) →
      (∀ j, 2 * ((radius : ℤ) + 2 * (mesh : ℤ)) + 1 ≤ A.upper j - A.lower j) ∧
      (∀ j, 2 * (reach : ℤ) + 4 * (mesh : ℤ) + (fat : ℤ) ≤ A.upper j - A.lower j) ∧
      (∀ j, ((max expansion laneWidth : ℕ) : ℤ) + 2 * (grow : ℤ) < A.upper j - A.lower j) ∧
      (∀ j, (combAtlas : ℤ) ≤ A.upper j - A.lower j) := by
  let grow := max (4 * mesh) (reach + 2 * mesh)
  let inset := fat + 4 * mesh
  let physicalNativeGap := radiusBound + 2 * mesh + 1 + stationaryGuard
  let clear := (2 * (radiusBound + 2 * mesh) + 1) + (radiusBound + 4 * mesh) +
    (radiusBound + 2 * mesh + inset) + (2 * (scale * (M : ℕ) + packetGap) + 2 * (radiusBound + 2 * mesh)) +
    (max 1 stationaryGuard + 2 * (radiusBound + 2 * mesh)) +
    (bandBound + bottom + top) + (max stationMinimum (4 * mesh) + expansion) +
    (1 + grow + grow + expansion + expansion) + (physicalNativeGap + grow + expansion)
  let size := 2 * (radiusBound + 2 * mesh) + 1 + (2 * reach + 4 * mesh + fat) +
    (max expansion laneWidth + 2 * grow + 1) + combAtlas
  refine ⟨physicalNativeGap, clear, size, by dsimp [physicalNativeGap]; omega, by dsimp [size]; omega, ?_⟩
  intro _ _ radius width G hR hW hG
  have h₁ : radius + 2 * mesh + 1 + stationaryGuard ≤ physicalNativeGap := by dsimp [physicalNativeGap]; omega
  have h₂ : 2 * (radius + 2 * mesh) + 1 ≤ G := by dsimp [clear] at hG; omega
  have h₃ : radius + 4 * mesh ≤ G := by dsimp [clear] at hG; omega
  have h₄ : radius + 2 * mesh + inset ≤ G := by dsimp [clear] at hG; omega
  have h₅ : 2 * (scale * (M : ℕ) + packetGap) + 2 * (radius + 2 * mesh) ≤ G := by dsimp [clear] at hG; omega
  have hGuard : max 1 stationaryGuard + 2 * (radius + 2 * mesh) ≤ G := by dsimp [clear] at hG; omega
  have h₆ : width + bottom + top ≤ G := by dsimp [clear] at hG; omega
  have h₇ : max stationMinimum (4 * mesh) + expansion ≤ G := by dsimp [clear] at hG; omega
  have h₈ : 1 + grow + grow + expansion + expansion ≤ G := by dsimp [clear] at hG; omega
  have h₉ : physicalNativeGap + grow + expansion ≤ G := by dsimp [clear] at hG; omega
  refine ⟨h₁, h₂, h₃, h₄, h₅, hGuard, h₆, h₇, h₈, h₉, fun A hA => ⟨?_, ?_, ?_, ?_⟩⟩
  · intro j
    have h : 2 * (radius + 2 * mesh) + 1 ≤ size := by dsimp [size]; omega
    exact (by exact_mod_cast h : _ ≤ (size : ℤ)).trans (hA j)
  · intro j
    have h : 2 * reach + 4 * mesh + fat ≤ size := by dsimp [size]; omega
    exact (by exact_mod_cast h : _ ≤ (size : ℤ)).trans (hA j)
  · intro j
    have h : max expansion laneWidth + 2 * grow < size := by dsimp [size]; omega
    exact (by exact_mod_cast h : _ < (size : ℤ)).trans_le (hA j)
  · intro j
    have h : combAtlas ≤ size := by dsimp [size]; omega
    exact (Int.ofNat_le.mpr h).trans (hA j)

end ContinuousRectangleTilings.LiteralCohortTags
