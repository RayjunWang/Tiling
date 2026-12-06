import Theorems.RectangleTilingsMarkers
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Int.Interval

/-!
# Separated and syndetic lattice markers

Specialization of clopen markers to the integer coordinate cube. Coordinate
distance is the sup-distance convention: every coordinate difference is at
most the displayed radius. The marker configuration uses `shiftFree (-u)` at
site `u`, matching the manuscript's action `x(u - g)`.
-/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

open Set TopologicalSpace Topology

def latticeCube (d R : ℕ) : Finset (Site d) :=
  Fintype.piFinset (fun _ : Fin d => Finset.Icc (-(R : ℤ)) (R : ℤ))

@[simp] theorem mem_latticeCube {d R : ℕ} (g : Site d) :
    g ∈ latticeCube d R ↔ ∀ i, |g i| ≤ (R : ℤ) := by
  simp only [latticeCube, Fintype.mem_piFinset, Finset.mem_Icc, abs_le]

@[simp] theorem zero_mem_latticeCube (d R : ℕ) : (0 : Site d) ∈ latticeCube d R := by
  simp only [mem_latticeCube, Pi.zero_apply, abs_zero]
  exact fun _ => Nat.cast_nonneg R

theorem neg_mem_latticeCube {d R : ℕ} {g : Site d} (hg : g ∈ latticeCube d R) :
    -g ∈ latticeCube d R := by
  simpa only [mem_latticeCube, Pi.neg_apply, abs_neg] using hg

def CoordinateDistLE {d : ℕ} (R : ℕ) (a b : Site d) : Prop :=
  ∀ i, |a i - b i| ≤ (R : ℤ)

theorem coordinateDistLE_iff_sub_mem_cube {d R : ℕ} (a b : Site d) :
    CoordinateDistLE R a b ↔ a - b ∈ latticeCube d R := by
  simp only [CoordinateDistLE, mem_latticeCube, Pi.sub_apply]

def LatticeSeparated {d : ℕ} (R : ℕ) (S : Set (Site d)) : Prop :=
  ∀ a ∈ S, ∀ b ∈ S, a ≠ b → ¬ CoordinateDistLE R a b

def LatticeSyndetic {d : ℕ} (R : ℕ) (S : Set (Site d)) : Prop :=
  ∀ a : Site d, ∃ b ∈ S, CoordinateDistLE R b a

theorem latticeSeparated_iff_coordinate_witness {d R : ℕ} (S : Set (Site d)) :
    LatticeSeparated R S ↔ ∀ a ∈ S, ∀ b ∈ S, a ≠ b →
      ∃ i, (R : ℤ) < |a i - b i| := by
  classical
  constructor
  · intro h a ha b hb hab
    obtain ⟨i, hi⟩ := not_forall.mp (h a ha b hb hab)
    exact ⟨i, lt_of_not_ge hi⟩
  · intro h a ha b hb hab hclose
    obtain ⟨i, hi⟩ := h a ha b hb hab
    exact (not_le_of_gt hi) (hclose i)

/-- Marker sites in the coordinate system based at a free configuration. -/
def markerPositions {d : ℕ} (M : Set (FreeBinaryShift d)) (x : FreeBinaryShift d) :
    Set (Site d) := {u | shiftFree (-u) x ∈ M}

theorem markerPositions_separated {d R : ℕ} {M : Set (FreeBinaryShift d)}
    (hM : ShiftIndependent (latticeCube d R) M) (x : FreeBinaryShift d) :
    LatticeSeparated R (markerPositions M x) := by
  intro a ha b hb hab hclose
  have hg : a - b ∈ latticeCube d R := (coordinateDistLE_iff_sub_mem_cube a b).mp hclose
  apply hM (a - b) hg (sub_ne_zero.mpr hab) (shiftFree (-a) x) ha
  have heq : (a - b) + -a = -b := by abel
  rw [marker_shiftFree_add, heq]
  exact hb

theorem markerPositions_syndetic {d R : ℕ} {M : Set (FreeBinaryShift d)}
    (hM : ∀ x : FreeBinaryShift d, ∃ g ∈ latticeCube d R, shiftFree g x ∈ M)
    (x : FreeBinaryShift d) : LatticeSyndetic R (markerPositions M x) := by
  intro a
  obtain ⟨g, hg, hmark⟩ := hM (shiftFree (-a) x)
  refine ⟨a - g, ?_, ?_⟩
  · change shiftFree (-(a - g)) x ∈ M
    have heq : g + -a = -(a - g) := by abel
    simpa only [marker_shiftFree_add, heq] using hmark
  · apply (coordinateDistLE_iff_sub_mem_cube (a - g) a).mpr
    have heq : (a - g) - a = -g := by abel
    rw [heq]
    exact neg_mem_latticeCube hg

/-- A clopen marker whose orbitwise sites are separated by more than `R` in
sup-distance and are within distance `R` of every lattice site. -/
theorem exists_clopen_lattice_marker (d R : ℕ) :
    ∃ M : Set (FreeBinaryShift d), IsClopen M ∧
      ∀ x : FreeBinaryShift d,
        LatticeSeparated R (markerPositions M x) ∧ LatticeSyndetic R (markerPositions M x) := by
  obtain ⟨M, hclopen, hind, hcover⟩ := exists_clopen_marker (latticeCube d R)
    (zero_mem_latticeCube d R) (fun _ hg => neg_mem_latticeCube hg)
  exact ⟨M, hclopen, fun x => ⟨markerPositions_separated hind x, markerPositions_syndetic hcover x⟩⟩

def markerConfiguration {d : ℕ} (M : Set (FreeBinaryShift d))
    (x : FreeBinaryShift d) : Site d → Bool :=
  fun u => M.boolIndicator (shiftFree (-u) x)

@[simp] theorem markerConfiguration_eq_true {d : ℕ} (M : Set (FreeBinaryShift d))
    (x : FreeBinaryShift d) (u : Site d) :
    markerConfiguration M x u = true ↔ u ∈ markerPositions M x :=
  (M.mem_iff_boolIndicator (shiftFree (-u) x)).symm

theorem markerConfiguration_true_set {d : ℕ} (M : Set (FreeBinaryShift d))
    (x : FreeBinaryShift d) :
    {u | markerConfiguration M x u = true} = markerPositions M x := by
  ext u
  exact markerConfiguration_eq_true M x u

theorem continuous_markerConfiguration {d : ℕ} {M : Set (FreeBinaryShift d)}
    (hM : IsClopen M) : Continuous (markerConfiguration M) := by
  apply continuous_pi
  intro u
  exact (continuous_boolIndicator_iff_isClopen M).mpr hM |>.comp (continuous_marker_shiftFree (-u))

theorem markerConfiguration_equivariant {d : ℕ} (M : Set (FreeBinaryShift d))
    (g : Site d) (x : FreeBinaryShift d) :
    markerConfiguration M (shiftFree g x) = shift g (markerConfiguration M x) := by
  funext u
  have heq : -u + g = -(u - g) := by abel
  simp only [markerConfiguration, shift, marker_shiftFree_add, heq]

/-- The marker sites can be selected as a continuous equivariant binary
configuration, with the same explicit separation and covering radii. -/
theorem exists_lattice_marker_configuration (d R : ℕ) :
    ∃ c : FreeBinaryShift d → (Site d → Bool), Continuous c ∧
      (∀ g x, c (shiftFree g x) = shift g (c x)) ∧
      ∀ x, LatticeSeparated R {u | c x u = true} ∧ LatticeSyndetic R {u | c x u = true} := by
  obtain ⟨M, hM, hpositions⟩ := exists_clopen_lattice_marker d R
  refine ⟨markerConfiguration M, continuous_markerConfiguration hM,
    markerConfiguration_equivariant M, ?_⟩
  intro x
  rw [markerConfiguration_true_set]
  exact hpositions x

end ContinuousRectangleTilings
