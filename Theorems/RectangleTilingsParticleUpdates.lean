import Theorems.RectangleTilingsArrayCharge
import Theorems.RectangleTilingsNeutralShellThree

/-!
# Literal positive particle update blocks in dimension three

The transverse baseline may be thickened, while the upward height increment
is the original normal side. The reverse residue relation uses the positive
remaining part of a complete period. Both blocks tile by the recorded original
type. Charge identities are proved in the period quotient, separately from
the existence of their actual tilings.
-/

set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section

namespace ContinuousRectangleTilings.ParticleUpdates

open scoped BigOperators

abbrev Period (M : ℕ+) := ProjectedArray.Base M

def prismSide (i : Fin 3) (R : Box 3) (a L : ℕ) : Fin 3 → ℕ :=
  fun j => if j = i then L else a * (R j : ℕ)

def prism (i : Fin 3) (R : Box 3) (a : ℕ) (v : Site 3) (L : ℕ) : HalfOpenLatticeBox 3 :=
  runGeometryBox v (prismSide i R a L)

@[simp] theorem prism_normal_width (i : Fin 3) (R : Box 3) (a : ℕ) (v : Site 3) (L : ℕ) :
    (prism i R a v L).upper i - (prism i R a v L).lower i = (L : ℤ) := by
  simp [prism, runGeometryBox, prismSide]

theorem prism_transverse_width (i : Fin 3) (R : Box 3) (a : ℕ) (v : Site 3) (L : ℕ)
    (j : Fin 3) (hji : j ≠ i) :
    (prism i R a v L).upper j - (prism i R a v L).lower j = ((a * (R j : ℕ) : ℕ) : ℤ) := by
  simp [prism, runGeometryBox, prismSide, hji]

theorem prism_ordered (i : Fin 3) (R : Box 3) (a : ℕ) (v : Site 3) (L : ℕ) :
    ∀ j, (prism i R a v L).lower j ≤ (prism i R a v L).upper j := by
  intro j
  change v j ≤ v j + ((prismSide i R a L j : ℕ) : ℤ)
  exact le_add_of_nonneg_right (Int.natCast_nonneg _)

/-- The partition uses a single original type, with literal anchors and
the exact normal interval retained. -/
theorem exists_prism_original_grid {P : Finset (Box 3)} (i : Fin 3) (R : ↥P)
    (a : ℕ) (v : Site 3) (L : ℕ) (hL : (R.val i : ℕ) ∣ L) :
    ∃ T : Finset (AnchoredBox P), (∀ B ∈ T, B.tile = R) ∧
      (T : Set (AnchoredBox P)).PairwiseDisjoint AnchoredBox.finsetCells ∧
      T.biUnion AnchoredBox.finsetCells = (prism i R.val a v L).finsetCells := by
  apply exists_multipleGridTiling _ R (prism_ordered i R.val a v L)
  intro j
  by_cases hji : j = i
  · subst j
    rw [prism_normal_width]
    exact_mod_cast hL
  · rw [prism_transverse_width i R.val a v L j hji]
    exact_mod_cast dvd_mul_left (R.val j : ℕ) a

theorem prism_positive {P : Finset (Box 3)} (i : Fin 3) (R : ↥P)
    (a : ℕ) (v : Site 3) (L : ℕ) (hL : (R.val i : ℕ) ∣ L) :
    FiniteRegionTiling P (prism i R.val a v L).finsetCells := by
  obtain ⟨T, _, hd, hc⟩ := exists_prism_original_grid i R a v L hL
  exact ⟨T, hd, hc⟩

theorem forward_block_positive {P : Finset (Box 3)} (i : Fin 3) (R : ↥P)
    (a : ℕ) (v : Site 3) (k : ℕ) :
    FiniteRegionTiling P
      (prism i R.val a (v + Pi.single i (k : ℤ)) (R.val i : ℕ)).finsetCells :=
  prism_positive i R a _ _ (dvd_refl _)

theorem reverse_length_dvd (M n : ℕ) (hdiv : n ∣ M) : n ∣ M - n :=
  Nat.dvd_sub_self_right.mpr (Or.inl hdiv)

theorem reverse_endpoint (M n k : ℕ) (hn : n ≤ M) : (k + n) + (M - n) = k + M := by omega

theorem reverse_phase (M n k : ℕ) (hn : n ≤ M) : Nat.ModEq M ((k + n) + (M - n)) k := by
  rw [reverse_endpoint M n k hn]
  exact Nat.modEq_iff_dvd.mpr (by simp)

theorem reverse_block_positive {P : Finset (Box 3)} (M : ℕ+) (i : Fin 3) (R : ↥P)
    (a : ℕ) (v : Site 3) (k : ℕ) (hMi : (R.val i : ℕ) ∣ (M : ℕ)) :
    FiniteRegionTiling P
      (prism i R.val a (v + Pi.single i ((k + (R.val i : ℕ) : ℕ) : ℤ))
        ((M : ℕ) - (R.val i : ℕ))).finsetCells :=
  prism_positive i R a _ _ (reverse_length_dvd _ _ hMi)

theorem reverse_length_pos {P : Finset (Box 3)} (M : ℕ+) (i : Fin 3) (R : ↥P)
    (hsmall : (R.val i : ℕ) < (M : ℕ)) : 0 < (M : ℕ) - (R.val i : ℕ) := Nat.sub_pos_of_lt hsmall

/-- The reverse update is an upward block of positive original-side
multiple, except that a full-period side needs no update. -/
theorem reverse_length_cases {P : Finset (Box 3)} (M : ℕ+) (i : Fin 3) (R : ↥P)
    (hMi : (R.val i : ℕ) ∣ (M : ℕ)) :
    (R.val i : ℕ) = (M : ℕ) ∨
      (0 < (M : ℕ) - (R.val i : ℕ) ∧ (R.val i : ℕ) ∣ (M : ℕ) - (R.val i : ℕ)) := by
  have hn := Nat.le_of_dvd M.pos hMi
  rcases lt_or_eq_of_le hn with hlt | heq
  · exact Or.inr ⟨Nat.sub_pos_of_lt hlt, reverse_length_dvd _ _ hMi⟩
  · exact Or.inl heq

/-- The exact period-quotient identity, with the literal starting height
and both forward and reverse lengths still present. -/
theorem intervalFactorCharge_reverse_period {A : Type*} [CommRing A]
    (x : Aˣ) (M n k : ℕ) (hn : n ≤ M) (hperiod : geometricFactor (x : A) M = 0) :
    intervalFactorCharge x ((k + n : ℕ) : ℤ) (M - n) =
      -intervalFactorCharge x (k : ℤ) n := by
  have hg : geometricFactor (x : A) n + (x : A) ^ n * geometricFactor (x : A) (M - n) = 0 := by
    rw [← geometricFactor_add, Nat.add_sub_of_le hn, hperiod]
  have hr : (x : A) ^ n * geometricFactor (x : A) (M - n) = -geometricFactor (x : A) n := by
    apply eq_neg_of_add_eq_zero_left
    rw [add_comm]
    exact hg
  unfold intervalFactorCharge
  simp only [Nat.cast_add, zpow_add, zpow_natCast, Units.val_mul, Units.val_pow_eq_pow_val]
  rw [mul_assoc, hr, mul_neg]

theorem scaled_transverse_factor_eq (M : ℕ+) (R : Box 3) (a : ℕ)
    (ha : Nat.ModEq (M : ℕ) a 1) (j : Fin 3) :
    geometricFactor (chargeCoordinate (ProjectedArray.periodPalette M) j : Period M) (a * (R j : ℕ)) =
      geometricFactor (chargeCoordinate (ProjectedArray.periodPalette M) j : Period M) (R j : ℕ) :=
  geometricFactor_eq_of_modEq_of_zero _ (M : ℕ) _ _
    (ProjectedArray.geometricFactor_period_eq_zero M j)
    (by simpa only [one_mul] using ha.mul (Nat.ModEq.refl (R j : ℕ)))

theorem forward_block_charge (M : ℕ+) (i : Fin 3) (R : Box 3) (a : ℕ)
    (ha : Nat.ModEq (M : ℕ) a 1) (v : Site 3) (k : ℕ) :
    finiteRegionCharge (ProjectedArray.periodPalette M)
      (prism i R a (v + Pi.single i (k : ℤ)) (R i : ℕ)).finsetCells =
      faceChargeMonomial (ProjectedArray.periodPalette M) v *
        (((chargeCoordinate (ProjectedArray.periodPalette M) i) ^ (k : ℤ) : (Period M)ˣ) : Period M) *
        rectangleCharge (ProjectedArray.periodPalette M) (fun j => (R j : ℕ)) := by
  rw [prism, ← show runGeometryCells (runGeometryBox (v + Pi.single i (k : ℤ))
      (prismSide i R a (R i : ℕ))) =
      (runGeometryBox (v + Pi.single i (k : ℤ)) (prismSide i R a (R i : ℕ))).finsetCells from rfl,
    finiteRegionCharge_runGeometryBox]
  unfold faceChargeMonomial
  rw [latticeMonomial_add, map_mul]
  have haxis := faceChargeMonomial_axis (ProjectedArray.periodPalette M) i (k : ℤ)
  unfold faceChargeMonomial at haxis
  rw [haxis]
  have hrect : rectangleCharge (ProjectedArray.periodPalette M) (prismSide i R a (R i : ℕ)) =
      rectangleCharge (ProjectedArray.periodPalette M) (fun j => (R j : ℕ)) := by
    rw [rectangleCharge_eq_prod, rectangleCharge_eq_prod]
    apply Finset.prod_congr rfl
    intro j _
    by_cases hji : j = i
    · subst j
      simp [prismSide]
    · simp only [prismSide, if_neg hji]
      exact scaled_transverse_factor_eq M R a ha j
  rw [hrect]

theorem mem_prism (i : Fin 3) (R : Box 3) (a : ℕ) (v : Site 3) (L : ℕ) (u : Site 3) :
    u ∈ (prism i R a v L).finsetCells ↔
      v i ≤ u i ∧ u i < v i + (L : ℤ) ∧
        ∀ j ≠ i, v j ≤ u j ∧ u j < v j + ((a * (R j : ℕ) : ℕ) : ℤ) := by
  rw [HalfOpenLatticeBox.mem_finsetCells_iff]
  change (∀ j, v j ≤ u j ∧ u j < v j + ((prismSide i R a L j : ℕ) : ℤ)) ↔ _
  constructor
  · intro h
    refine ⟨(h i).1, ?_, fun j hji => ?_⟩
    · simpa only [prismSide, if_pos rfl] using (h i).2
    · simpa only [prismSide, if_neg hji] using h j
  · rintro ⟨hlo, hhi, htrans⟩ j
    by_cases hji : j = i
    · subst j
      simpa only [prismSide, if_pos rfl] using And.intro hlo hhi
    · simpa only [prismSide, if_neg hji] using htrans j hji

/-- The new part of a prefix is exactly the literal upward update block. -/
theorem prism_prefix_difference (i : Fin 3) (R : Box 3) (a : ℕ) (v : Site 3) (k L : ℕ) :
    (prism i R a v (k + L)).finsetCells \ (prism i R a v k).finsetCells =
      (prism i R a (v + Pi.single i (k : ℤ)) L).finsetCells := by
  ext u
  rw [Finset.mem_sdiff, mem_prism, mem_prism, mem_prism]
  constructor
  · rintro ⟨⟨hlo, hhi, htrans⟩, hn⟩
    have hk : v i + (k : ℤ) ≤ u i := by
      by_contra! hlt
      exact hn ⟨hlo, hlt, htrans⟩
    refine ⟨by simpa only [Pi.add_apply, Pi.single_eq_same] using hk, ?_, ?_⟩
    · simpa only [Pi.add_apply, Pi.single_eq_same, Nat.cast_add, add_assoc] using hhi
    · intro j hji
      simpa [hji] using htrans j hji
  · rintro ⟨hlo, hhi, htrans⟩
    have hk : v i + (k : ℤ) ≤ u i := by simpa only [Pi.add_apply, Pi.single_eq_same] using hlo
    have hbase (j : Fin 3) (hji : j ≠ i) :
        v j ≤ u j ∧ u j < v j + ((a * (R j : ℕ) : ℕ) : ℤ) := by
      simpa [hji] using htrans j hji
    refine ⟨⟨?_, ?_, hbase⟩, fun hu => (not_lt_of_ge hk) hu.2.1⟩
    · have hk0 : (0 : ℤ) ≤ k := Int.natCast_nonneg _
      omega
    · simpa only [Pi.add_apply, Pi.single_eq_same, Nat.cast_add, add_assoc] using hhi

theorem prism_prefix_disjoint_update (i : Fin 3) (R : Box 3) (a : ℕ) (v : Site 3) (k L : ℕ) :
    Disjoint (prism i R a v k).finsetCells
      (prism i R a (v + Pi.single i (k : ℤ)) L).finsetCells := by
  rw [← prism_prefix_difference]
  exact Finset.disjoint_sdiff

def transverseFactor (M : ℕ+) (i : Fin 3) (R : Box 3) (a : ℕ) : Period M :=
  ∏ j : Fin 2, geometricFactor
    (chargeCoordinate (ProjectedArray.periodPalette M) (i.succAbove j) : Period M)
    (a * (R (i.succAbove j) : ℕ))

theorem prism_charge_factor (M : ℕ+) (i : Fin 3) (R : Box 3) (a : ℕ)
    (v : Site 3) (k L : ℕ) :
    finiteRegionCharge (ProjectedArray.periodPalette M)
      (prism i R a (v + Pi.single i (k : ℤ)) L).finsetCells =
      faceChargeMonomial (ProjectedArray.periodPalette M) v *
        intervalFactorCharge (chargeCoordinate (ProjectedArray.periodPalette M) i) (k : ℤ) L *
        transverseFactor M i R a := by
  rw [prism, ← show runGeometryCells (runGeometryBox (v + Pi.single i (k : ℤ))
      (prismSide i R a L)) =
      (runGeometryBox (v + Pi.single i (k : ℤ)) (prismSide i R a L)).finsetCells from rfl,
    finiteRegionCharge_runGeometryBox, rectangleCharge_eq_prod, Fin.prod_univ_succAbove _ i]
  unfold faceChargeMonomial
  rw [latticeMonomial_add, map_mul]
  have haxis := faceChargeMonomial_axis (ProjectedArray.periodPalette M) i (k : ℤ)
  unfold faceChargeMonomial at haxis
  rw [haxis]
  unfold intervalFactorCharge transverseFactor
  simp only [prismSide, if_true, if_neg (Fin.succAbove_ne i _)]
  ring

theorem reverse_block_charge (M : ℕ+) (i : Fin 3) (R : Box 3) (a : ℕ)
    (v : Site 3) (k : ℕ) (hMi : (R i : ℕ) ∣ (M : ℕ)) :
    finiteRegionCharge (ProjectedArray.periodPalette M)
      (prism i R a (v + Pi.single i ((k + (R i : ℕ) : ℕ) : ℤ))
        ((M : ℕ) - (R i : ℕ))).finsetCells =
      -finiteRegionCharge (ProjectedArray.periodPalette M)
        (prism i R a (v + Pi.single i (k : ℤ)) (R i : ℕ)).finsetCells := by
  rw [prism_charge_factor, prism_charge_factor,
    intervalFactorCharge_reverse_period _ (M : ℕ) (R i : ℕ) k (Nat.le_of_dvd M.pos hMi)
      (ProjectedArray.geometricFactor_period_eq_zero M i)]
  ring

/-- Exact algebraic state difference for the actual literal prefixes. -/
theorem prefix_charge_difference (M : ℕ+) (i : Fin 3) (R : Box 3) (a : ℕ)
    (v : Site 3) (k L : ℕ) :
    finiteRegionCharge (ProjectedArray.periodPalette M) (prism i R a v (k + L)).finsetCells -
        finiteRegionCharge (ProjectedArray.periodPalette M) (prism i R a v k).finsetCells =
      finiteRegionCharge (ProjectedArray.periodPalette M)
        (prism i R a (v + Pi.single i (k : ℤ)) L).finsetCells := by
  have hsub : (prism i R a v k).finsetCells ⊆ (prism i R a v (k + L)).finsetCells := by
    intro u hu
    obtain ⟨hlo, hhi, ht⟩ := (mem_prism i R a v k u).mp hu
    apply (mem_prism i R a v (k + L) u).mpr
    refine ⟨hlo, ?_, ht⟩
    have hL0 : (0 : ℤ) ≤ L := Int.natCast_nonneg _
    push_cast
    omega
  rw [← prism_prefix_difference]
  exact (finiteRegionCharge_sdiff_of_subset _ _ _ hsub).symm

theorem forward_prefix_update_charge (M : ℕ+) (i : Fin 3) (R : Box 3) (a : ℕ)
    (ha : Nat.ModEq (M : ℕ) a 1) (v : Site 3) (k : ℕ) :
    finiteRegionCharge (ProjectedArray.periodPalette M) (prism i R a v (k + (R i : ℕ))).finsetCells -
        finiteRegionCharge (ProjectedArray.periodPalette M) (prism i R a v k).finsetCells =
      faceChargeMonomial (ProjectedArray.periodPalette M) v *
        (((chargeCoordinate (ProjectedArray.periodPalette M) i) ^ (k : ℤ) : (Period M)ˣ) : Period M) *
        rectangleCharge (ProjectedArray.periodPalette M) (fun j => (R j : ℕ)) := by
  rw [prefix_charge_difference, forward_block_charge M i R a ha]

theorem reverse_prefix_update_charge (M : ℕ+) (i : Fin 3) (R : Box 3) (a : ℕ)
    (ha : Nat.ModEq (M : ℕ) a 1) (v : Site 3) (k : ℕ) (hMi : (R i : ℕ) ∣ (M : ℕ)) :
    finiteRegionCharge (ProjectedArray.periodPalette M) (prism i R a v (k + (M : ℕ))).finsetCells -
        finiteRegionCharge (ProjectedArray.periodPalette M) (prism i R a v (k + (R i : ℕ))).finsetCells =
      -(faceChargeMonomial (ProjectedArray.periodPalette M) v *
        (((chargeCoordinate (ProjectedArray.periodPalette M) i) ^ (k : ℤ) : (Period M)ˣ) : Period M) *
        rectangleCharge (ProjectedArray.periodPalette M) (fun j => (R j : ℕ))) := by
  rw [← reverse_endpoint (M : ℕ) (R i : ℕ) k (Nat.le_of_dvd M.pos hMi),
    prefix_charge_difference, reverse_block_charge M i R a v k hMi, forward_block_charge M i R a ha]

theorem baseline_side_phase (M : ℕ+) (a n : ℕ) (ha : Nat.ModEq (M : ℕ) a 1) :
    Nat.ModEq (M : ℕ) (a * n) n := by
  simpa only [one_mul] using ha.mul (Nat.ModEq.refl n)

/-- The carrier for M adjacent baseline particles: normal type k, row
width a*M, and remaining transverse width a. -/
def rowCarrier (M : ℕ+) (i row : Fin 3) (a : ℕ) (v : Site 3) (k : ℕ) : HalfOpenLatticeBox 3 :=
  prism i (axisBar row M) a v k

theorem rowCarrier_row_width (M : ℕ+) (i row : Fin 3) (hri : row ≠ i)
    (a : ℕ) (v : Site 3) (k : ℕ) :
    (rowCarrier M i row a v k).upper row - (rowCarrier M i row a v k).lower row =
      (((M : ℕ) * a : ℕ) : ℤ) := by
  rw [rowCarrier, prism_transverse_width i _ a v k row hri, axisBar_same, Nat.mul_comm]

/-- Row and column birth/death carriers are genuinely tileable by the
original palette once both the baseline and the literal type are large. -/
theorem exists_row_packet_tiling_threshold {P : Finset (Box 3)} (hP : TwoAxisCondition P)
    (M : ℕ+) (hM : ∀ R ∈ P, ∀ i : Fin 3, (R i : ℕ) ∣ (M : ℕ)) :
    ∃ cutoff : ℕ, ∀ (i row : Fin 3), row ≠ i → ∀ (a : ℕ) (v : Site 3) (k : ℕ),
      cutoff ≤ a → cutoff ≤ k → FiniteRegionTiling P (rowCarrier M i row a v k).finsetCells := by
  obtain ⟨cutoff, hfill⟩ := hP.exists_periodicAxisBoxTiling_threshold_three (M : ℕ) hM
  refine ⟨cutoff, fun i row hri a v k ha hk => hfill _ ?_ ?_⟩
  · intro j
    by_cases hji : j = i
    · subst j
      rw [rowCarrier, prism_normal_width]
      exact_mod_cast hk
    · rw [rowCarrier, prism_transverse_width i _ a v k j hji]
      have hm : a ≤ a * (axisBar row M j : ℕ) := by
        calc
          a = a * 1 := (Nat.mul_one a).symm
          _ ≤ a * (axisBar row M j : ℕ) := Nat.mul_le_mul_left a (axisBar row M j).pos
      exact_mod_cast ha.trans hm
  · refine ⟨row, ?_⟩
    rw [rowCarrier_row_width M i row hri]
    exact_mod_cast dvd_mul_right (M : ℕ) a

theorem rowCarrier_period_charge_eq_zero (M : ℕ+) (i row : Fin 3) (hri : row ≠ i)
    (a : ℕ) (v : Site 3) (k : ℕ) :
    finiteRegionCharge (ProjectedArray.periodPalette M) (rowCarrier M i row a v k).finsetCells = 0 := by
  rw [rowCarrier, prism, ← show runGeometryCells
      (runGeometryBox v (prismSide i (axisBar row M) a k)) =
      (runGeometryBox v (prismSide i (axisBar row M) a k)).finsetCells from rfl,
    finiteRegionCharge_runGeometryBox, rectangleCharge_eq_prod, Fin.prod_univ_succAbove _ row]
  simp only [prismSide, if_neg hri, axisBar_same]
  have hz : geometricFactor (chargeCoordinate (ProjectedArray.periodPalette M) row : Period M)
      (a * (M : ℕ)) = 0 := by
    rw [Nat.mul_comm, geometricFactor_mul, ProjectedArray.geometricFactor_period_eq_zero, zero_mul]
  rw [hz, zero_mul, mul_zero]

theorem canonical_update_height_bound (M : ℕ+) (r n : ℕ) (hr : r < (M : ℕ))
    (hn : n ≤ (M : ℕ)) : (M : ℕ) + r + n < 3 * (M : ℕ) := by omega

theorem canonical_reverse_height_bound (M : ℕ+) (r n : ℕ) (hr : r < (M : ℕ))
    (hn : n ≤ (M : ℕ)) : ((M : ℕ) + r + n) + ((M : ℕ) - n) < 3 * (M : ℕ) := by omega

end ContinuousRectangleTilings.ParticleUpdates
