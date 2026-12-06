import Theorems.RectangleTilingsAdic
import Theorems.RectangleTilingsFiniteTorus

set_option autoImplicit false

namespace ContinuousRectangleTilings

theorem adicDivisible_iff_torusQuotient_eq_zero {d q k : ℕ} (u : Site d) :
    AdicDivisible q k u ↔ torusQuotient d (q ^ k) u = 0 := by
  constructor
  · intro hu
    funext i
    change (u i : ZMod (q ^ k)) = 0
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2
    simpa only [Nat.cast_pow] using hu i
  · intro hu i
    change (q : ℤ) ^ k ∣ u i
    have hi := congrFun hu i
    change (u i : ZMod (q ^ k)) = 0 at hi
    simpa only [Nat.cast_pow] using (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 hi

theorem adicConfiguration_periodicOffZero {d : ℕ} (q : ℕ) (hq : 2 ≤ q)
    (k : ℕ) (a b : Site d) (hab : torusQuotient d (q ^ k) a = torusQuotient d (q ^ k) b)
    (ha : torusQuotient d (q ^ k) a ≠ 0) :
    adicConfiguration q hq a = adicConfiguration q hq b := by
  have hanot : ¬ AdicDivisible q k a :=
    fun h => ha ((adicDivisible_iff_torusQuotient_eq_zero a).mp h)
  have hsub : AdicDivisible q k (a - b) :=
    (adicDivisible_iff_torusQuotient_eq_zero (a - b)).mpr (by rw [map_sub, hab, sub_self])
  have h' := adicConfiguration_sub_of_divisible q hq hanot hsub
  have hcancel : a - (a - b) = b := by abel
  rw [hcancel] at h'
  exact h'.symm

/-- The uniform-power-period case of the finite-torus transfer for this tiling space. -/
theorem HasContinuousTiling.exists_torusTiling {d q : ℕ} {P : Finset (Box d)}
    (h : HasContinuousTiling P) (hq : 2 ≤ q) :
    ∃ k : ℕ, ∃ t : TorusSite d (q ^ k) → TileLabel P, IsTorusTiling t := by
  let x := adicConfiguration (d := d) q hq
  have hsep := adicConfiguration_finite_separation (d := d) q hq
  have hfree : binaryOrbitClosure x ⊆ {y | IsFree y} :=
    binaryOrbitClosure_subset_free_of_finite_separation x hsep
  exact exists_torusTiling_of_periodicOffZero hq h x hfree
    (adicConfiguration_periodicOffZero q hq)

/-- The volume gcd obstruction for a continuous tiling of the free binary shift. -/
theorem HasContinuousTiling.volumeGCDOne {d : ℕ} {P : Finset (Box d)}
    (h : HasContinuousTiling P) : VolumeGCDOne P := by
  apply volumeGCDOne_of_prime_successor_torus_tilings P
  intro p hp
  exact h.exists_torusTiling (q := p + 1) (by have := hp.two_le; omega)

end ContinuousRectangleTilings
