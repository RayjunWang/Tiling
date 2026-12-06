import Theorems.RectangleTilingsMarkerColoring
import Theorems.RectangleTilingsFaceLevels

/-!
# Uniformly many colors for separated lattice markers

The packing bound converts radius-`R` separation into a degree bound at
distance `K*(R+1)`. The resulting number of colors depends only on dimension
and `K`, and is independent of the marker scale `R`.
-/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

open Set TopologicalSpace Topology

def uniformMarkerColorCount (d K : ℕ) : ℕ := (2 * K + 1) ^ d + 1

abbrev UniformMarkerColor (d K : ℕ) := Fin (uniformMarkerColorCount d K)

theorem uniformMarkerColorCount_le_dimension_four {d K : ℕ} (hd : d ≤ 4) :
    uniformMarkerColorCount d K ≤ (2 * K + 1) ^ 4 + 1 := by
  exact Nat.add_le_add_right (Nat.pow_le_pow_right (by omega : 0 < 2 * K + 1) hd) 1

/-- A scale-independent degree estimate for the actual finite-shift graph on
the marker configurations. -/
theorem markerDegreeBound_of_lattice_separation {d R K : ℕ}
    (A : Set (FreeBinaryShift d))
    (hsep : ∀ x : FreeBinaryShift d, LatticeSeparated R (markerPositions A x)) :
    MarkerDegreeBound (latticeCube d (K * (R + 1))) A ((2 * K + 1) ^ d) := by
  classical
  intro x _
  let F := latticeCube d (K * (R + 1))
  let S := markerNeighbors F A x
  have hSsep : LatticeSeparated R (S : Set (Site d)) := by
    intro a ha b hb hab hclose
    have hpa : -a ∈ markerPositions A x := by
      change shiftFree (-(-a)) x ∈ A
      simpa only [neg_neg] using ((mem_markerNeighbors F A x a).mp ha).2.2
    have hpb : -b ∈ markerPositions A x := by
      change shiftFree (-(-b)) x ∈ A
      simpa only [neg_neg] using ((mem_markerNeighbors F A x b).mp hb).2.2
    apply hsep x (-a) hpa (-b) hpb (fun h => hab (neg_injective h))
    intro i
    change |-a i - -b i| ≤ (R : ℤ)
    rw [neg_sub_neg, abs_sub_comm]
    exact hclose i
  have hSnear : ∀ u ∈ S, CoordinateDistLE (K * (R + 1)) u (0 : Site d) := by
    intro u hu
    apply (coordinateDistLE_iff_sub_mem_cube u 0).mpr
    simpa only [sub_zero] using ((mem_markerNeighbors F A x u).mp hu).1
  exact card_le_of_separated_in_cube S 0 hSsep hSnear

/-- Given separated clopen marker sites, color every orbit continuously and
equivariantly so that nearby distinct marker sites have different colors. -/
theorem exists_uniform_marker_coloring {d R K : ℕ} (A : Set (FreeBinaryShift d))
    (hA : IsClopen A)
    (hsep : ∀ x : FreeBinaryShift d, LatticeSeparated R (markerPositions A x)) :
    ∃ c : FreeBinaryShift d → (Site d → UniformMarkerColor d K), Continuous c ∧
      (∀ g x, c (shiftFree g x) = shift g (c x)) ∧
      ∀ x a b, a ∈ markerPositions A x → b ∈ markerPositions A x → a ≠ b →
        CoordinateDistLE (K * (R + 1)) a b → c x a ≠ c x b := by
  exact exists_equivariant_lattice_marker_coloring (K * (R + 1)) ((2 * K + 1) ^ d)
    A hA (markerDegreeBound_of_lattice_separation A hsep)

/-- The separated, syndetic marker set and its uniformly finite proper
coloring can be selected together, at every scale and in every dimension. -/
theorem exists_uniform_colored_lattice_markers (d R K : ℕ) :
    ∃ A : Set (FreeBinaryShift d), IsClopen A ∧
      (∀ x : FreeBinaryShift d,
        LatticeSeparated R (markerPositions A x) ∧ LatticeSyndetic R (markerPositions A x)) ∧
      ∃ c : FreeBinaryShift d → (Site d → UniformMarkerColor d K), Continuous c ∧
        (∀ g x, c (shiftFree g x) = shift g (c x)) ∧
        ∀ x a b, a ∈ markerPositions A x → b ∈ markerPositions A x → a ≠ b →
          CoordinateDistLE (K * (R + 1)) a b → c x a ≠ c x b := by
  obtain ⟨A, hA, hpositions⟩ := exists_clopen_lattice_marker d R
  obtain ⟨c, hc, heq, hproper⟩ := exists_uniform_marker_coloring A hA (fun x => (hpositions x).1)
  exact ⟨A, hA, hpositions, c, hc, heq, hproper⟩

end ContinuousRectangleTilings
