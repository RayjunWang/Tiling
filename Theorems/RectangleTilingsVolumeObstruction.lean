import Theorems.RectangleTilingsArithmetic
import Theorems.RectangleTilingsTorus
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Finite-torus volume counting

A partition certificate is an actual bijection between the finite torus and
the disjoint union of the offset sets of its constituent tiles. Consequently
the torus cardinality is the sum of the original tile volumes. This module
proves the arithmetic contradiction used in manuscript lines 108--119; it
does not assume or assert the topological finite-torus lifting theorem.
-/

set_option autoImplicit false

namespace ContinuousRectangleTilings

open scoped BigOperators

universe u

theorem card_offset {d : ℕ} (R : Box d) : Fintype.card (Offset R) = volume R := by
  simp [Offset, volume, Fintype.card_pi]

/-- Exact counting for a finite family of original tile offset sets. -/
theorem torus_card_eq_sum_volumes {d m : ℕ} [NeZero m]
    {palette : Finset (Box d)} {α : Type u} [Fintype α]
    (shape : α → ↥palette)
    (partition : (Fin d → ZMod m) ≃ (Σ t : α, Offset (shape t).val)) :
    m ^ d = ∑ t : α, volume (shape t).val := by
  calc
    m ^ d = Fintype.card (Fin d → ZMod m) := by
      simp [ZMod.card]
    _ = Fintype.card (Σ t : α, Offset (shape t).val) := Fintype.card_congr partition
    _ = ∑ t : α, volume (shape t).val := by simp [Fintype.card_sigma, Offset, volume]

/-- Any common divisor of the palette's tile volumes divides a tiled torus. -/
theorem common_divisor_dvd_torus_card {d m : ℕ} [NeZero m]
    {palette : Finset (Box d)} {α : Type u} [Fintype α]
    (shape : α → ↥palette)
    (partition : (Fin d → ZMod m) ≃ (Σ t : α, Offset (shape t).val))
    (p : ℕ) (hdiv : ∀ R ∈ palette, p ∣ volume R) : p ∣ m ^ d := by
  rw [torus_card_eq_sum_volumes shape partition]
  exact Finset.dvd_sum (fun t _ => hdiv (shape t).val (shape t).property)

/-- A finite torus partition into offset sets of original palette shapes.
No torus labeling or topological lifting theorem is built into this data. -/
structure TorusPartitionCertificate {d : ℕ} (palette : Finset (Box d)) (m : ℕ) where
  TileIndex : Type
  [fintypeTileIndex : Fintype TileIndex]
  shape : TileIndex → ↥palette
  partition : (Fin d → ZMod m) ≃ (Σ t : TileIndex, Offset (shape t).val)

attribute [instance] TorusPartitionCertificate.fintypeTileIndex

theorem TorusPartitionCertificate.card_eq_sum_volumes {d m : ℕ} [NeZero m]
    {palette : Finset (Box d)} (C : TorusPartitionCertificate palette m) :
    m ^ d = ∑ t : C.TileIndex, volume (C.shape t).val :=
  torus_card_eq_sum_volumes C.shape C.partition

theorem TorusPartitionCertificate.common_divisor_dvd {d m : ℕ} [NeZero m]
    {palette : Finset (Box d)} (C : TorusPartitionCertificate palette m)
    (p : ℕ) (hdiv : ∀ R ∈ palette, p ∣ volume R) : p ∣ m ^ d :=
  common_divisor_dvd_torus_card C.shape C.partition p hdiv

theorem prime_not_dvd_successor_pow_pow {p : ℕ} (hp : Nat.Prime p) (k d : ℕ) :
    ¬ p ∣ ((p + 1) ^ k) ^ d := by
  intro h
  have hsucc : p ∣ p + 1 := hp.dvd_of_dvd_pow (hp.dvd_of_dvd_pow h)
  have hone : p ∣ 1 := (Nat.dvd_add_iff_right (dvd_refl p)).mpr hsucc
  exact hp.ne_one (Nat.dvd_one.mp hone)

theorem no_nonempty_partition_prime_successor_pow {d : ℕ} {palette : Finset (Box d)}
    {p : ℕ} (hp : Nat.Prime p) (hdiv : ∀ R ∈ palette, p ∣ volume R) (k : ℕ) :
    ¬ Nonempty (TorusPartitionCertificate palette ((p + 1) ^ k)) := by
  rintro ⟨C⟩
  letI : NeZero ((p + 1) ^ k) := ⟨pow_ne_zero k (Nat.succ_ne_zero p)⟩
  exact prime_not_dvd_successor_pow_pow hp k d (C.common_divisor_dvd p hdiv)

/-- The finite counting part of the volume obstruction. A separate lifting
theorem can supply partitions at the displayed prime-successor periods. -/
theorem volumeGCDOne_of_prime_successor_torus_partitions {d : ℕ}
    (palette : Finset (Box d))
    (hpartitions : ∀ p : ℕ, Nat.Prime p →
      ∃ k : ℕ, Nonempty (TorusPartitionCertificate palette ((p + 1) ^ k))) :
    VolumeGCDOne palette := by
  change palette.gcd volume = 1
  apply Nat.eq_one_iff_not_exists_prime_dvd.mpr
  intro p hp hpgcd
  obtain ⟨k, hk⟩ := hpartitions p hp
  apply no_nonempty_partition_prime_successor_pow hp _ k hk
  intro R hR
  exact hpgcd.trans (Finset.gcd_dvd hR)

/-- The exact local-consistency model supplies a genuine finite partition. -/
noncomputable def IsTorusTiling.partitionCertificate {d m : ℕ} [NeZero m]
    {palette : Finset (Box d)} {x : TorusSite d m → TileLabel palette}
    (hx : IsTorusTiling x) : TorusPartitionCertificate palette m where
  TileIndex := TorusTileIndex x
  fintypeTileIndex := inferInstance
  shape := torusTileShape x
  partition := hx.partitionEquiv

theorem IsTorusTiling.common_divisor_dvd {d m : ℕ} [NeZero m]
    {palette : Finset (Box d)} {x : TorusSite d m → TileLabel palette}
    (hx : IsTorusTiling x) (p : ℕ) (hdiv : ∀ R ∈ palette, p ∣ volume R) :
    p ∣ m ^ d :=
  hx.partitionCertificate.common_divisor_dvd p hdiv

theorem no_torus_tiling_prime_successor_pow {d : ℕ} {palette : Finset (Box d)}
    {p : ℕ} (hp : Nat.Prime p) (hdiv : ∀ R ∈ palette, p ∣ volume R) (k : ℕ) :
    ¬ ∃ x : TorusSite d ((p + 1) ^ k) → TileLabel palette, IsTorusTiling x := by
  rintro ⟨x, hx⟩
  letI : NeZero ((p + 1) ^ k) := ⟨pow_ne_zero k (Nat.succ_ne_zero p)⟩
  exact no_nonempty_partition_prime_successor_pow hp hdiv k ⟨hx.partitionCertificate⟩

/-- Volume gcd one follows as soon as literal torus tilings exist at one
prime-successor period for every prime. The required existence statement is
kept explicit; it is not proved by the finite counting argument alone. -/
theorem volumeGCDOne_of_prime_successor_torus_tilings {d : ℕ}
    (palette : Finset (Box d))
    (htilings : ∀ p : ℕ, Nat.Prime p → ∃ k : ℕ,
      ∃ x : TorusSite d ((p + 1) ^ k) → TileLabel palette, IsTorusTiling x) :
    VolumeGCDOne palette := by
  apply volumeGCDOne_of_prime_successor_torus_partitions palette
  intro p hp
  obtain ⟨k, x, hx⟩ := htilings p hp
  letI : NeZero ((p + 1) ^ k) := ⟨pow_ne_zero k (Nat.succ_ne_zero p)⟩
  exact ⟨k, ⟨hx.partitionCertificate⟩⟩

end ContinuousRectangleTilings
