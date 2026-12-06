import Theorems.RectangleTilingsPlacedArrayCharge

/-! Normal shifts by the common period preserve actual array charges in
the Laurent array quotient. This uses the recorded original tile type. -/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings.ProjectedArray

variable {P : Finset (Box 4)}

theorem footprint_period_polynomial_mem (M : ℕ+) (i : Fin 4) (a : Atom P)
    (hM : (a.tile.val i : ℕ) ∣ (M : ℕ)) :
    Polynomial.C (footprintCharge M i a) * geometricFactor Polynomial.X (M : ℕ) ∈ relationIdeal P M i := by
  obtain ⟨d, hd⟩ := geometricFactor_dvd_of_dvd (Polynomial.X : Polynomial (Base M)) hM
  have he : Polynomial.C (footprintCharge M i a) * geometricFactor Polynomial.X (M : ℕ) =
      (Polynomial.C (faceChargeMonomial (periodPalette M) a.anchor) * d) *
        originalRelation M i a.tile := by
    rw [hd, footprintCharge, originalRelation, map_mul]
    ring
  rw [he]
  exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨a.tile, rfl⟩)

theorem arrayLaurent_period_factor_zero (M : ℕ+) (i : Fin 4) (a : Atom P)
    (hM : (a.tile.val i : ℕ) ∣ (M : ℕ)) :
    Ideal.Quotient.mk (laurentRelationIdeal P M i)
      (LaurentPolynomial.C (footprintCharge M i a) * geometricFactor (LaurentPolynomial.T 1) (M : ℕ)) = 0 := by
  have h : Polynomial.toLaurent (Polynomial.C (footprintCharge M i a) *
      geometricFactor Polynomial.X (M : ℕ)) ∈ laurentRelationIdeal P M i :=
    Ideal.mem_map_of_mem Polynomial.toLaurent (footprint_period_polynomial_mem M i a hM)
  have h' := (Ideal.Quotient.eq_zero_iff_mem).mpr h
  rw [map_mul, Polynomial.toLaurent_C, map_geometricFactor, Polynomial.toLaurent_X] at h'
  exact h'

theorem arrayLaurent_period_shift (M : ℕ+) (i : Fin 4) (a : Atom P)
    (hM : (a.tile.val i : ℕ) ∣ (M : ℕ)) :
    Ideal.Quotient.mk (laurentRelationIdeal P M i)
      (LaurentPolynomial.T ((M : ℕ) : ℤ) * Polynomial.toLaurent (atomCharge M i a)) =
        Ideal.Quotient.mk (laurentRelationIdeal P M i) (Polynomial.toLaurent (atomCharge M i a)) := by
  let Q := Ideal.Quotient.mk (laurentRelationIdeal P M i)
  let x : LaurentPolynomial (Base M) := LaurentPolynomial.T 1
  have he : (LaurentPolynomial.T ((M : ℕ) : ℤ) : LaurentPolynomial (Base M)) - 1 =
      geometricFactor x (M : ℕ) * (x - 1) := by
    have hx : x ^ (M : ℕ) = LaurentPolynomial.T ((M : ℕ) : ℤ) := by
      simp [x, LaurentPolynomial.T_pow]
    rw [← hx, ← geom_sum_mul, geometricFactor]
  apply sub_eq_zero.mp
  change Q (LaurentPolynomial.T ((M : ℕ) : ℤ) * Polynomial.toLaurent (atomCharge M i a)) -
    Q (Polynomial.toLaurent (atomCharge M i a)) = 0
  have hAtom : Polynomial.toLaurent (atomCharge M i a) =
      LaurentPolynomial.C (footprintCharge M i a) * geometricFactor x a.height := by
    rw [atomCharge, map_mul, Polynomial.toLaurent_C, map_geometricFactor, Polynomial.toLaurent_X]
  rw [← map_sub, show LaurentPolynomial.T ((M : ℕ) : ℤ) * Polynomial.toLaurent (atomCharge M i a) -
      Polynomial.toLaurent (atomCharge M i a) =
      (LaurentPolynomial.T ((M : ℕ) : ℤ) - 1) * Polynomial.toLaurent (atomCharge M i a) by ring,
    he, hAtom]
  change Q ((geometricFactor x (M : ℕ) * (x - 1)) *
    (LaurentPolynomial.C (footprintCharge M i a) * geometricFactor x a.height)) = 0
  rw [show (geometricFactor x (M : ℕ) * (x - 1)) *
      (LaurentPolynomial.C (footprintCharge M i a) * geometricFactor x a.height) =
      (LaurentPolynomial.C (footprintCharge M i a) * geometricFactor x (M : ℕ)) *
        ((x - 1) * geometricFactor x a.height) by ring, map_mul]
  rw [arrayLaurent_period_factor_zero M i a hM, zero_mul]

theorem arrayLaurent_shift_of_modEq (M : ℕ+) (i : Fin 4) (a : Atom P)
    (hM : (a.tile.val i : ℕ) ∣ (M : ℕ)) {s t : ℤ}
    (hst : Int.ModEq ((M : ℕ) : ℤ) s t) :
    Ideal.Quotient.mk (laurentRelationIdeal P M i)
        (LaurentPolynomial.T s * Polynomial.toLaurent (atomCharge M i a)) =
      Ideal.Quotient.mk (laurentRelationIdeal P M i)
        (LaurentPolynomial.T t * Polynomial.toLaurent (atomCharge M i a)) := by
  let Q := Ideal.Quotient.mk (laurentRelationIdeal P M i)
  let A := Polynomial.toLaurent (atomCharge M i a)
  let value (z : ℤ) := Q (LaurentPolynomial.T z * A)
  have hstep (z : ℤ) : value (z + ((M : ℕ) : ℤ)) = value z := by
    calc
      _ = Q (LaurentPolynomial.T z) * Q (LaurentPolynomial.T ((M : ℕ) : ℤ) * A) := by
        simp only [value, LaurentPolynomial.T_add, mul_assoc, map_mul]
      _ = Q (LaurentPolynomial.T z) * Q A := by
        rw [show Q (LaurentPolynomial.T ((M : ℕ) : ℤ) * A) = Q A from arrayLaurent_period_shift M i a hM]
      _ = value z := (map_mul Q _ _).symm
  have hmultiple (r : ℤ) : value (s + ((M : ℕ) : ℤ) * r) = value s := by
    induction r using Int.induction_on with
    | zero => simp
    | succ n ih =>
      calc
        _ = value ((s + ((M : ℕ) : ℤ) * (n : ℤ)) + ((M : ℕ) : ℤ)) := by
          congr 1; ring
        _ = value (s + ((M : ℕ) : ℤ) * (n : ℤ)) := hstep _
        _ = value s := ih
    | pred n ih =>
      calc
        _ = value ((s + ((M : ℕ) : ℤ) * (-(n : ℤ) - 1)) + ((M : ℕ) : ℤ)) := (hstep _).symm
        _ = value (s + ((M : ℕ) : ℤ) * (-(n : ℤ))) := by
          congr 1; ring
        _ = value s := ih
  obtain ⟨r, hr⟩ := Int.modEq_iff_add_fac.mp hst
  change value s = value t
  rw [hr]
  exact (hmultiple r).symm

theorem mappedFatAtomCharge_start_congr (M : ℕ+) (i : Fin 4) (a : Atom P) (scale : ℕ)
    (ha : Nat.ModEq (M : ℕ) scale 1) (hM : (a.tile.val i : ℕ) ∣ (M : ℕ))
    {s t : ℤ} (hst : Int.ModEq ((M : ℕ) : ℤ) s t) :
    regionChargeToArrayLaurent P M i (finiteRegionCharge P (fatAtomRegion i a scale s)) =
      regionChargeToArrayLaurent P M i (finiteRegionCharge P (fatAtomRegion i a scale t)) := by
  rw [regionChargeToArrayLaurent_fatAtom M i a scale ha s,
    regionChargeToArrayLaurent_fatAtom M i a scale ha t]
  exact arrayLaurent_shift_of_modEq M i a hM hst

theorem arrayPolynomial_height_eq_residue (M : ℕ+) (i : Fin 4) (a : Atom P)
    (hM : (a.tile.val i : ℕ) ∣ (M : ℕ)) (h : ℕ) :
    Ideal.Quotient.mk (relationIdeal P M i) (atomCharge M i {a with height := h}) =
      Ideal.Quotient.mk (relationIdeal P M i) (atomCharge M i {a with height := h % (M : ℕ)}) := by
  let Q := Ideal.Quotient.mk (relationIdeal P M i)
  let x : Polynomial (Base M) := Polynomial.X
  let f := Polynomial.C (footprintCharge M i a)
  let r := h % (M : ℕ)
  let n := (M : ℕ) * (h / (M : ℕ))
  have hf : Q (f * geometricFactor x (M : ℕ)) = 0 :=
    (Ideal.Quotient.eq_zero_iff_mem).mpr (footprint_period_polynomial_mem M i a hM)
  obtain ⟨d, hd⟩ := geometricFactor_dvd_of_dvd x (show (M : ℕ) ∣ n from dvd_mul_right _ _)
  have hn : Q (f * geometricFactor x n) = 0 := by
    rw [hd, ← mul_assoc, map_mul, hf, zero_mul]
  have hh : geometricFactor x h = geometricFactor x r + x ^ r * geometricFactor x n := by
    rw [← geometricFactor_add]
    exact congrArg (geometricFactor x) (Nat.mod_add_div h (M : ℕ)).symm
  change Q (f * geometricFactor x h) = Q (f * geometricFactor x r)
  rw [hh, mul_add, map_add]
  have he : f * (x ^ r * geometricFactor x n) = x ^ r * (f * geometricFactor x n) := by ring
  rw [he, map_mul Q (x ^ r) (f * geometricFactor x n), hn, mul_zero, add_zero]

theorem mappedFatAtomCharge_height_congr (M : ℕ+) (i : Fin 4) (a : Atom P) (scale : ℕ)
    (ha : Nat.ModEq (M : ℕ) scale 1) (hM : (a.tile.val i : ℕ) ∣ (M : ℕ))
    (start : ℤ) (h k : ℕ) (hk : Nat.ModEq (M : ℕ) h k) :
    regionChargeToArrayLaurent P M i
        (finiteRegionCharge P (fatAtomRegion i {a with height := h} scale start)) =
      regionChargeToArrayLaurent P M i
        (finiteRegionCharge P (fatAtomRegion i {a with height := k} scale start)) := by
  have hq := (arrayPolynomial_height_eq_residue M i a hM h).trans
    ((congrArg (fun j : ℕ => Ideal.Quotient.mk (relationIdeal P M i)
      (atomCharge M i {a with height := j})) hk).trans
      ((arrayPolynomial_height_eq_residue M i a hM k).symm))
  have hL := congrArg (positiveToLaurentQuotient P M i) hq
  simp only [positiveToLaurentQuotient_mk] at hL
  rw [regionChargeToArrayLaurent_fatAtom M i _ scale ha start,
    regionChargeToArrayLaurent_fatAtom M i _ scale ha start, map_mul, map_mul, hL]

theorem mappedFatArrayCharge_rephase {ι : Type*} (M : ℕ+) (i : Fin 4)
    (hM : ∀ R ∈ P, (R i : ℕ) ∣ (M : ℕ)) (I : Finset ι)
    (a : ι → Atom P) (scale : ℕ) (ha : Nat.ModEq (M : ℕ) scale 1)
    (starts : ι → ℤ) (start : ℤ) (types : ι → ℕ)
    (hstart : ∀ j ∈ I, Int.ModEq ((M : ℕ) : ℤ) (starts j) start)
    (htype : ∀ j ∈ I, Nat.ModEq (M : ℕ) (a j).height (types j))
    (hdis : (I : Set ι).PairwiseDisjoint (fun j => fatAtomRegion i (a j) scale (starts j))) :
    regionChargeToArrayLaurent P M i
        (finiteRegionCharge P (I.biUnion fun j => fatAtomRegion i (a j) scale (starts j))) =
      Ideal.Quotient.mk (laurentRelationIdeal P M i)
        (LaurentPolynomial.T start *
          Polynomial.toLaurent
            (inventoryCharge M i (placedArrayInventory I fun j => { a j with height := types j }))) := by
  let b (j : ι) : Atom P := { a j with height := types j }
  have hsum : finiteRegionCharge P (I.biUnion fun j => fatAtomRegion i (a j) scale (starts j)) =
      ∑ j ∈ I, finiteRegionCharge P (fatAtomRegion i (a j) scale (starts j)) := by
    unfold finiteRegionCharge
    exact Finset.sum_biUnion hdis
  change _ = (Ideal.Quotient.mk (laurentRelationIdeal P M i))
    (LaurentPolynomial.T start * Polynomial.toLaurent (inventoryCharge M i (placedArrayInventory I b)))
  rw [hsum, map_sum, inventoryCharge_placedArrayInventory, map_sum, Finset.mul_sum, map_sum]
  apply Finset.sum_congr rfl
  intro j hj
  have hd := hM (a j).tile.val (a j).tile.property
  calc
    _ = regionChargeToArrayLaurent P M i (finiteRegionCharge P (fatAtomRegion i (a j) scale start)) :=
      mappedFatAtomCharge_start_congr M i (a j) scale ha hd (hstart j hj)
    _ = regionChargeToArrayLaurent P M i (finiteRegionCharge P (fatAtomRegion i (b j) scale start)) :=
      mappedFatAtomCharge_height_congr M i (a j) scale ha hd start _ _ (htype j hj)
    _ = _ := regionChargeToArrayLaurent_fatAtom M i (b j) scale ha start

/-- Physically separated arrays on different cuts give a grouped positive
replacement path after rephasing their starts and their individual types. -/
theorem heightGrouped_path_of_mapped_fatArray_charge_eq {ι κ : Type*}
    (M : ℕ+) (i : Fin 4) (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ))
    (I : Finset ι) (a : ι → Atom P) (J : Finset κ) (b : κ → Atom P)
    (scaleA scaleB : ℕ) (ha : Nat.ModEq (M : ℕ) scaleA 1) (hb : Nat.ModEq (M : ℕ) scaleB 1)
    (startsA : ι → ℤ) (startsB : κ → ℤ) (start : ℤ) (typesA : ι → ℕ) (typesB : κ → ℕ)
    (hstartA : ∀ j ∈ I, Int.ModEq ((M : ℕ) : ℤ) (startsA j) start)
    (hstartB : ∀ j ∈ J, Int.ModEq ((M : ℕ) : ℤ) (startsB j) start)
    (htypeA : ∀ j ∈ I, Nat.ModEq (M : ℕ) (a j).height (typesA j))
    (htypeB : ∀ j ∈ J, Nat.ModEq (M : ℕ) (b j).height (typesB j))
    (haDisj : (I : Set ι).PairwiseDisjoint (fun j => fatAtomRegion i (a j) scaleA (startsA j)))
    (hbDisj : (J : Set κ).PairwiseDisjoint (fun j => fatAtomRegion i (b j) scaleB (startsB j)))
    (h : regionChargeToArrayLaurent P M i
          (finiteRegionCharge P (I.biUnion fun j => fatAtomRegion i (a j) scaleA (startsA j))) =
        regionChargeToArrayLaurent P M i
          (finiteRegionCharge P (J.biUnion fun j => fatAtomRegion i (b j) scaleB (startsB j)))) :
    HeightGroupedArrayPath M i
      (placedArrayInventory I fun j => { a j with height := typesA j })
      (placedArrayInventory J fun j => { b j with height := typesB j }) := by
  have hside (R : Box 4) (hR : R ∈ P) := hM R hR i
  rw [mappedFatArrayCharge_rephase M i hside I a scaleA ha startsA start typesA hstartA htypeA haDisj,
    mappedFatArrayCharge_rephase M i hside J b scaleB hb startsB start typesB hstartB htypeB hbDisj] at h
  have hcancel := congrArg (fun x =>
    Ideal.Quotient.mk (laurentRelationIdeal P M i) (LaurentPolynomial.T (-start)) * x) h
  dsimp only at hcancel
  simp_rw [← map_mul, ← mul_assoc, ← LaurentPolynomial.T_add, neg_add_cancel,
    LaurentPolynomial.T_zero, one_mul] at hcancel
  apply ArrayPath.to_heightGrouped
  apply (arrayPath_iff_mem_relationIdeal M i hM _ _).mpr
  exact positive_relation_of_laurent_eq M i hside _ _ hcancel

theorem heightGrouped_path_of_rephased_fatArray_charge_eq {ι κ : Type*}
    (M : ℕ+) (i : Fin 4) (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ))
    (I : Finset ι) (a : ι → Atom P) (J : Finset κ) (b : κ → Atom P)
    (scaleA scaleB : ℕ) (ha : Nat.ModEq (M : ℕ) scaleA 1) (hb : Nat.ModEq (M : ℕ) scaleB 1)
    (startsA : ι → ℤ) (startsB : κ → ℤ) (start : ℤ) (typesA : ι → ℕ) (typesB : κ → ℕ)
    (hstartA : ∀ j ∈ I, Int.ModEq ((M : ℕ) : ℤ) (startsA j) start)
    (hstartB : ∀ j ∈ J, Int.ModEq ((M : ℕ) : ℤ) (startsB j) start)
    (htypeA : ∀ j ∈ I, Nat.ModEq (M : ℕ) (a j).height (typesA j))
    (htypeB : ∀ j ∈ J, Nat.ModEq (M : ℕ) (b j).height (typesB j))
    (haDisj : (I : Set ι).PairwiseDisjoint (fun j => fatAtomRegion i (a j) scaleA (startsA j)))
    (hbDisj : (J : Set κ).PairwiseDisjoint (fun j => fatAtomRegion i (b j) scaleB (startsB j)))
    (h : finiteRegionCharge P (I.biUnion fun j => fatAtomRegion i (a j) scaleA (startsA j)) =
      finiteRegionCharge P (J.biUnion fun j => fatAtomRegion i (b j) scaleB (startsB j))) :
    HeightGroupedArrayPath M i
      (placedArrayInventory I fun j => { a j with height := typesA j })
      (placedArrayInventory J fun j => { b j with height := typesB j }) :=
  heightGrouped_path_of_mapped_fatArray_charge_eq M i hM I a J b scaleA scaleB ha hb
    startsA startsB start typesA typesB hstartA hstartB htypeA htypeB haDisj hbDisj
    (congrArg (regionChargeToArrayLaurent P M i) h)

end ContinuousRectangleTilings.ProjectedArray
