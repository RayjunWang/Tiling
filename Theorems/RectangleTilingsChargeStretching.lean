import Theorems.RectangleTilingsPhaseInversion
import Theorems.RectangleTilingsRunCompression
import Theorems.RectangleTilingsRunGeometry

/-!
# Admissible stretching and exact charge statements

Unit increments congruent to one preserve interval-length residues and
original-grid divisibility. This preserves original tileability and total
charge. Individual three-dimensional rectangle charges are periodic under
P. In dimension four only mixed two-axis corrections vanish in general;
the annulus argument does not identify a compressed fragment with its stretch.
-/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

open scoped BigOperators

/-- An admissible coordinate mesh has each unit increment congruent to one. -/
def AdmissibleChargeMesh (M : ℕ) (φ : ℤ → ℤ) : Prop :=
  ∀ t : ℤ, Int.ModEq (M : ℤ) (φ (t + 1) - φ t) 1

theorem AdmissibleChargeMesh.modEq_from_zero {M : ℕ} {φ : ℤ → ℤ}
    (hφ : AdmissibleChargeMesh M φ) (t : ℤ) :
    Int.ModEq (M : ℤ) (φ t - φ 0) t := by
  induction t using Int.induction_on with
  | zero => simp [Int.ModEq]
  | succ n ih =>
    have h := (hφ (n : ℤ)).add ih
    convert h using 1
    all_goals ring
  | pred n ih =>
    have hs : Int.ModEq (M : ℤ) (φ (-(n : ℤ)) - φ (-(n : ℤ) - 1)) 1 := by
      simpa only [sub_add_cancel] using hφ (-(n : ℤ) - 1)
    have h := ih.sub hs
    convert h using 1
    all_goals ring

theorem AdmissibleChargeMesh.interval_modEq {M : ℕ} {φ : ℤ → ℤ}
    (hφ : AdmissibleChargeMesh M φ) (a b : ℤ) :
    Int.ModEq (M : ℤ) (φ b - φ a) (b - a) := by
  have h := (hφ.modEq_from_zero b).sub (hφ.modEq_from_zero a)
  convert h using 1
  all_goals ring

/-- Divisors of M divide stretched intervals whenever they divide the original interval. -/
theorem AdmissibleChargeMesh.dvd_interval {M : ℕ} {φ : ℤ → ℤ}
    (hφ : AdmissibleChargeMesh M φ) (n a b : ℤ) (hnM : n ∣ (M : ℤ))
    (hn : n ∣ b - a) : n ∣ φ b - φ a := by
  have hd := hnM.trans (hφ.interval_modEq a b).dvd
  have h := dvd_sub hn hd
  convert h using 1
  all_goals ring

def stretchedLatticeBox {d : ℕ} (φ : Fin d → ℤ → ℤ) (B : HalfOpenLatticeBox d) :
    HalfOpenLatticeBox d := ⟨fun i => φ i (B.lower i), fun i => φ i (B.upper i)⟩

/-- Every original-grid carrier stretches to a positive finite tiling by the
same original tile. Individual fragments need not keep their old charges. -/
theorem exists_stretchedGridTiling {d : ℕ} {P : Finset (Box d)} (R : ↥P)
    (M : ℕ) (hM : ∀ i, (R.val i : ℕ) ∣ M) (φ : Fin d → ℤ → ℤ)
    (hφ : ∀ i, AdmissibleChargeMesh M (φ i)) (hmono : ∀ i, Monotone (φ i))
    (B : HalfOpenLatticeBox d) (hordered : ∀ i, B.lower i ≤ B.upper i)
    (hdvd : ∀ i, (R.val i : ℤ) ∣ B.upper i - B.lower i) :
    ∃ T : Finset (AnchoredBox P), (∀ C ∈ T, C.tile = R) ∧
      (T : Set (AnchoredBox P)).PairwiseDisjoint AnchoredBox.finsetCells ∧
      T.biUnion AnchoredBox.finsetCells = (stretchedLatticeBox φ B).finsetCells := by
  apply exists_multipleGridTiling
  · intro i
    exact hmono i (hordered i)
  · intro i
    apply (hφ i).dvd_interval (R.val i : ℤ) (B.lower i) (B.upper i) _ (hdvd i)
    exact_mod_cast hM i

theorem stretchedGrid_totalCharge_eq_zero {d : ℕ} {P : Finset (Box d)} (R : ↥P)
    (M : ℕ) (hM : ∀ i, (R.val i : ℕ) ∣ M) (φ : Fin d → ℤ → ℤ)
    (hφ : ∀ i, AdmissibleChargeMesh M (φ i)) (hmono : ∀ i, Monotone (φ i))
    (B : HalfOpenLatticeBox d) (hordered : ∀ i, B.lower i ≤ B.upper i)
    (hdvd : ∀ i, (R.val i : ℤ) ∣ B.upper i - B.lower i) :
    finiteRegionCharge P (stretchedLatticeBox φ B).finsetCells = 0 := by
  obtain ⟨T, _, hdisj, hcover⟩ := exists_stretchedGridTiling R M hM φ hφ hmono B hordered hdvd
  rw [← hcover]
  exact finiteRegionCharge_tile_union T hdisj

/-- A vanishing geometric factor makes every longer factor depend only on
the length residue; this hypothesis holds on each axis in dimension three. -/
theorem geometricFactor_eq_mod_of_zero {A : Type*} [CommSemiring A] (x : A) (M n : ℕ)
    (hzero : geometricFactor x M = 0) : geometricFactor x n = geometricFactor x (n % M) := by
  nth_rw 1 [← Nat.mod_add_div n M]
  rw [geometricFactor_add, geometricFactor_mul, hzero, zero_mul, mul_zero, add_zero]

theorem geometricFactor_eq_of_modEq_of_zero {A : Type*} [CommSemiring A]
    (x : A) (M a b : ℕ) (hzero : geometricFactor x M = 0) (hab : Nat.ModEq M a b) :
    geometricFactor x a = geometricFactor x b := by
  rw [geometricFactor_eq_mod_of_zero x M a hzero, geometricFactor_eq_mod_of_zero x M b hzero]
  exact congrArg (geometricFactor x) hab

theorem unit_zpow_eq_of_modEq_of_geometricFactor_zero {A : Type*} [CommRing A]
    (x : Aˣ) (M : ℕ) (hzero : geometricFactor (x : A) M = 0)
    (a b : ℤ) (hab : Int.ModEq (M : ℤ) a b) : x ^ a = x ^ b := by
  have hpval : (x : A) ^ M = 1 := by
    apply sub_eq_zero.mp
    rw [← geom_sum_mul, ← geometricFactor, hzero, zero_mul]
  have hp : x ^ M = 1 := Units.ext (by simpa only [Units.val_pow_eq_pow_val, Units.val_one] using hpval)
  obtain ⟨t, ht⟩ := Int.modEq_iff_add_fac.mp hab
  rw [ht, zpow_add, zpow_mul, zpow_natCast, hp, one_zpow, mul_one]

/-- The exact Laurent factor of an interval with an integer lower endpoint. -/
def intervalFactorCharge {A : Type*} [CommRing A] (x : Aˣ) (a : ℤ) (n : ℕ) : A :=
  ((x ^ a : Aˣ) : A) * geometricFactor (x : A) n

def boxFactorCharge {d : ℕ} (P : Finset (Box d)) (anchor : Site d) (side : Fin d → ℕ) :
    RectangleChargeRing P := ∏ i : Fin d, intervalFactorCharge (chargeCoordinate P i) (anchor i) (side i)

private def chargeLatticeUnitHom {d : ℕ} (P : Finset (Box d)) :
    Multiplicative (Site d) →* (RectangleChargeRing P)ˣ :=
  (Units.map (Ideal.Quotient.mk (rectangleChargeIdeal P)).toMonoidHom).comp
    (AddMonoidAlgebra.of ℤ (Site d)).toHomUnits

private theorem chargeLatticeUnitHom_eq_prod {d : ℕ} (P : Finset (Box d)) (u : Site d) :
    chargeLatticeUnitHom P (Multiplicative.ofAdd u) =
      ∏ i : Fin d, (chargeCoordinate P i) ^ (u i) := by
  have hu : u = ∑ i : Fin d, u i • (Pi.single i (1 : ℤ) : Site d) := by
    funext j
    simp [Finset.sum_apply, Pi.single_apply]
  calc
    _ = chargeLatticeUnitHom P (Multiplicative.ofAdd
        (∑ i : Fin d, u i • (Pi.single i (1 : ℤ) : Site d))) := congrArg _ (congrArg Multiplicative.ofAdd hu)
    _ = ∏ i : Fin d, chargeLatticeUnitHom P
        (Multiplicative.ofAdd (u i • (Pi.single i (1 : ℤ) : Site d))) := by rw [ofAdd_sum, map_prod]
    _ = _ := by
      apply Finset.prod_congr rfl
      intro i _
      rw [ofAdd_zsmul, map_zpow]
      rfl

/-- The multivariate factor expression is the actual finite-region charge,
including boxes with negative anchors or zero side lengths. -/
theorem finiteRegionCharge_eq_boxFactorCharge {d : ℕ} (P : Finset (Box d))
    (anchor : Site d) (side : Fin d → ℕ) :
    finiteRegionCharge P (runGeometryCells (runGeometryBox anchor side)) = boxFactorCharge P anchor side := by
  have hm : Ideal.Quotient.mk (rectangleChargeIdeal P) (latticeMonomial anchor) =
      ∏ i : Fin d, (((chargeCoordinate P i) ^ anchor i : (RectangleChargeRing P)ˣ) : RectangleChargeRing P) := by
    change ((chargeLatticeUnitHom P (Multiplicative.ofAdd anchor) : (RectangleChargeRing P)ˣ) :
      RectangleChargeRing P) = _
    rw [chargeLatticeUnitHom_eq_prod]
    exact map_prod (Units.coeHom (RectangleChargeRing P)) _ _
  rw [finiteRegionCharge_runGeometryBox, hm, rectangleCharge_eq_prod, ← Finset.prod_mul_distrib]
  rfl

/-- Exact individual translated-box charge invariance in dimension three. -/
theorem TwoAxisCondition.boxFactorCharge_eq_of_modEq_three {P : Finset (Box 3)}
    (hP : TwoAxisCondition P) (M : ℕ)
    (hM : ∀ R ∈ P, ∀ i : Fin 3, (R i : ℕ) ∣ M)
    (a b : Site 3) (r s : Fin 3 → ℕ)
    (hab : ∀ i, Int.ModEq (M : ℤ) (a i) (b i)) (hrs : ∀ i, Nat.ModEq M (r i) (s i)) :
    boxFactorCharge P a r = boxFactorCharge P b s := by
  apply Finset.prod_congr rfl
  intro i _
  unfold intervalFactorCharge
  rw [unit_zpow_eq_of_modEq_of_geometricFactor_zero _ M (hP.singleAxisCharge_eq_zero i M hM)
    (a i) (b i) (hab i)]
  rw [geometricFactor_eq_of_modEq_of_zero _ M _ _ (hP.singleAxisCharge_eq_zero i M hM) (hrs i)]

theorem TwoAxisCondition.finiteRegionCharge_eq_of_box_modEq_three {P : Finset (Box 3)}
    (hP : TwoAxisCondition P) (M : ℕ)
    (hM : ∀ R ∈ P, ∀ i : Fin 3, (R i : ℕ) ∣ M)
    (a b : Site 3) (r s : Fin 3 → ℕ)
    (hab : ∀ i, Int.ModEq (M : ℤ) (a i) (b i)) (hrs : ∀ i, Nat.ModEq M (r i) (s i)) :
    finiteRegionCharge P (runGeometryCells (runGeometryBox a r)) =
      finiteRegionCharge P (runGeometryCells (runGeometryBox b s)) := by
  rw [finiteRegionCharge_eq_boxFactorCharge, finiteRegionCharge_eq_boxFactorCharge]
  exact hP.boxFactorCharge_eq_of_modEq_three M hM a b r s hab hrs

def latticeBoxSideLengths {d : ℕ} (B : HalfOpenLatticeBox d) : Fin d → ℕ :=
  fun i => (B.upper i - B.lower i).toNat

theorem runGeometryBox_sideLengths_eq {d : ℕ} (B : HalfOpenLatticeBox d)
    (hordered : ∀ i, B.lower i ≤ B.upper i) :
    runGeometryBox B.lower (latticeBoxSideLengths B) = B := by
  apply HalfOpenLatticeBox.ext
  · rfl
  · funext i
    change B.lower i + ((B.upper i - B.lower i).toNat : ℤ) = B.upper i
    rw [Int.toNat_of_nonneg (sub_nonneg.mpr (hordered i))]
    ring

theorem stretchedLatticeBox_sideLengths_modEq {d : ℕ} (M : ℕ) (φ : Fin d → ℤ → ℤ)
    (hφ : ∀ i, AdmissibleChargeMesh M (φ i)) (hmono : ∀ i, Monotone (φ i))
    (B : HalfOpenLatticeBox d) (hordered : ∀ i, B.lower i ≤ B.upper i) (i : Fin d) :
    Nat.ModEq M (latticeBoxSideLengths (stretchedLatticeBox φ B) i) (latticeBoxSideLengths B i) := by
  apply Int.natCast_modEq_iff.mp
  change Int.ModEq (M : ℤ)
    (((φ i (B.upper i) - φ i (B.lower i)).toNat : ℕ) : ℤ)
    (((B.upper i - B.lower i).toNat : ℕ) : ℤ)
  rw [Int.toNat_of_nonneg (sub_nonneg.mpr (hmono i (hordered i))),
    Int.toNat_of_nonneg (sub_nonneg.mpr (hordered i))]
  exact (hφ i).interval_modEq _ _

/-- In dimension three admissible zero-fixed stretching preserves each
literal translated box charge, not just the sum over its fragments. -/
theorem TwoAxisCondition.finiteRegionCharge_stretchedBox_eq_three {P : Finset (Box 3)}
    (hP : TwoAxisCondition P) (M : ℕ) (hM : ∀ R ∈ P, ∀ i : Fin 3, (R i : ℕ) ∣ M)
    (φ : Fin 3 → ℤ → ℤ) (hφ : ∀ i, AdmissibleChargeMesh M (φ i))
    (hmono : ∀ i, Monotone (φ i)) (hzero : ∀ i, φ i 0 = 0)
    (B : HalfOpenLatticeBox 3) (hordered : ∀ i, B.lower i ≤ B.upper i) :
    finiteRegionCharge P (stretchedLatticeBox φ B).finsetCells = finiteRegionCharge P B.finsetCells := by
  have hnew : ∀ i, (stretchedLatticeBox φ B).lower i ≤ (stretchedLatticeBox φ B).upper i :=
    fun i => hmono i (hordered i)
  have hanchor (i : Fin 3) : Int.ModEq (M : ℤ) ((stretchedLatticeBox φ B).lower i) (B.lower i) := by
    simpa only [stretchedLatticeBox, hzero i, sub_zero] using (hφ i).modEq_from_zero (B.lower i)
  have h := hP.finiteRegionCharge_eq_of_box_modEq_three M hM
    (stretchedLatticeBox φ B).lower B.lower (latticeBoxSideLengths (stretchedLatticeBox φ B))
    (latticeBoxSideLengths B) hanchor (stretchedLatticeBox_sideLengths_modEq M φ hφ hmono B hordered)
  rw [runGeometryBox_sideLengths_eq _ hnew, runGeometryBox_sideLengths_eq _ hordered] at h
  exact h

theorem TwoAxisCondition.latticeBoxCharge_zero_of_two_multiple_sides_four
    {P : Finset (Box 4)} (hP : TwoAxisCondition P) (M : ℕ)
    (hM : ∀ R ∈ P, ∀ i : Fin 4, (R i : ℕ) ∣ M)
    (B : HalfOpenLatticeBox 4) (hordered : ∀ i, B.lower i ≤ B.upper i)
    (i j : Fin 4) (hij : i ≠ j)
    (hi : (M : ℤ) ∣ B.upper i - B.lower i) (hj : (M : ℤ) ∣ B.upper j - B.lower j) :
    finiteRegionCharge P B.finsetCells = 0 := by
  have hdvd (k : Fin 4) (hk : (M : ℤ) ∣ B.upper k - B.lower k) : M ∣ latticeBoxSideLengths B k := by
    have hcast : ((latticeBoxSideLengths B k : ℕ) : ℤ) = B.upper k - B.lower k :=
      Int.toNat_of_nonneg (sub_nonneg.mpr (hordered k))
    rw [← hcast] at hk
    exact_mod_cast hk
  have hc := hP.rectangleCharge_eq_zero_of_two_multiple_sides M hM
    (latticeBoxSideLengths B) i j hij (hdvd i hi) (hdvd j hj)
  have h := finiteRegionCharge_runGeometryBox P B.lower (latticeBoxSideLengths B)
  rw [runGeometryBox_sideLengths_eq _ hordered] at h
  change finiteRegionCharge P B.finsetCells = _ at h
  rw [h, hc, mul_zero]

/-- Four-dimensional pieces with two M-divisible directions keep zero
charge under admissible stretching. This does not assert general fragment invariance. -/
theorem TwoAxisCondition.stretchedBoxCharge_zero_of_two_multiple_sides_four
    {P : Finset (Box 4)} (hP : TwoAxisCondition P) (M : ℕ)
    (hM : ∀ R ∈ P, ∀ i : Fin 4, (R i : ℕ) ∣ M)
    (φ : Fin 4 → ℤ → ℤ) (hφ : ∀ i, AdmissibleChargeMesh M (φ i)) (hmono : ∀ i, Monotone (φ i))
    (B : HalfOpenLatticeBox 4) (hordered : ∀ i, B.lower i ≤ B.upper i)
    (i j : Fin 4) (hij : i ≠ j)
    (hi : (M : ℤ) ∣ B.upper i - B.lower i) (hj : (M : ℤ) ∣ B.upper j - B.lower j) :
    finiteRegionCharge P (stretchedLatticeBox φ B).finsetCells = 0 := by
  apply hP.latticeBoxCharge_zero_of_two_multiple_sides_four M hM (stretchedLatticeBox φ B)
    (fun k => hmono k (hordered k)) i j hij
  · exact (hφ i).dvd_interval (M : ℤ) _ _ (dvd_refl _) hi
  · exact (hφ j).dvd_interval (M : ℤ) _ _ (dvd_refl _) hj

/-- Under P in dimension three, each multivariate rectangle charge is
individually invariant under coordinatewise residue-preserving side changes. -/
theorem TwoAxisCondition.rectangleCharge_eq_of_side_modEq_three
    {P : Finset (Box 3)} (hP : TwoAxisCondition P) (M : ℕ)
    (hM : ∀ R ∈ P, ∀ i : Fin 3, (R i : ℕ) ∣ M) (a b : Fin 3 → ℕ)
    (hab : ∀ i, Nat.ModEq M (a i) (b i)) : rectangleCharge P a = rectangleCharge P b := by
  rw [rectangleCharge_eq_prod, rectangleCharge_eq_prod]
  apply Finset.prod_congr rfl
  intro i _
  exact geometricFactor_eq_of_modEq_of_zero _ M _ _ (hP.singleAxisCharge_eq_zero i M hM) (hab i)

/-- Every site's orthant label is uniquely determined, so the full fragment
vector sums to the actual charge of the region. -/
theorem sum_orthantFragmentCharge {d : ℕ} (P : Finset (Box d)) (region : Finset (Site d)) :
    (∑ σ : Fin d → Bool, orthantFragmentCharge P region σ) = finiteRegionCharge P region := by
  classical
  unfold orthantFragmentCharge finiteRegionCharge
  simp only [Finset.sum_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro u _
  let σu : Fin d → Bool := fun i => decide (0 ≤ u i)
  have horth (σ : Fin d → Bool) : InCoordinateOrthant σ u ↔ σ = σu := by
    constructor
    · intro h
      funext i
      have hi := h i
      by_cases hpos : 0 ≤ u i
      · have hσ : σ i = true := by
          cases hσ : σ i with
          | false => simp only [hσ, Bool.false_eq_true, if_false] at hi; omega
          | true => rfl
        simp only [σu, decide_eq_true hpos, hσ]
      · have hσ : σ i = false := by
          cases hσ : σ i with
          | false => rfl
          | true => simp only [hσ, if_true] at hi; exact False.elim (hpos hi)
        simp only [σu, decide_eq_false hpos, hσ]
    · rintro rfl i
      by_cases hi : 0 ≤ u i
      · simpa only [σu, decide_eq_true hi, if_true] using hi
      · simpa only [σu, decide_eq_false hi, Bool.false_eq_true, if_false] using lt_of_not_ge hi
  simp only [horth, Finset.sum_ite_eq', Finset.mem_univ, if_true]

/-- Across all fragments a stretched original-grid carrier still has zero
total charge, even when its individual four-dimensional fragments change. -/
theorem stretchedGrid_sum_fragmentCharge_eq_zero {d : ℕ} {P : Finset (Box d)} (R : ↥P)
    (M : ℕ) (hM : ∀ i, (R.val i : ℕ) ∣ M) (φ : Fin d → ℤ → ℤ)
    (hφ : ∀ i, AdmissibleChargeMesh M (φ i)) (hmono : ∀ i, Monotone (φ i))
    (B : HalfOpenLatticeBox d) (hordered : ∀ i, B.lower i ≤ B.upper i)
    (hdvd : ∀ i, (R.val i : ℤ) ∣ B.upper i - B.lower i) :
    (∑ σ : Fin d → Bool, orthantFragmentCharge P (stretchedLatticeBox φ B).finsetCells σ) = 0 := by
  rw [sum_orthantFragmentCharge]
  exact stretchedGrid_totalCharge_eq_zero R M hM φ hφ hmono B hordered hdvd

end ContinuousRectangleTilings
