import Theorems.RectangleTilingsGroupedArrayConverters

/-! Realize a neutral array birth at prescribed physical anchors. -/

set_option autoImplicit false
set_option maxHeartbeats 2400000
noncomputable section

namespace ContinuousRectangleTilings.ProjectedArray

open scoped BigOperators

variable {P : Finset (Box 4)}

/-- The room may use any sufficiently separated array positions.
This permits births in one grouping of the tracks and deaths in another
while the arrays occupy the same physical lanes in between. -/
theorem exists_positivePrescribedNeutralArrayBirth_four (hP : TwoAxisCondition P) (M : ℕ+) (i : Fin 4)
    (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)) :
    ∃ lower upper minScale : ℕ,
      0 < lower ∧ 0 < upper ∧ 0 < minScale ∧
      ∀ scale : ℕ, minScale ≤ scale → Nat.ModEq (M : ℕ) scale 1 →
      ∀ maxCount : ℕ, ∃ margin room bound : ℕ, 0 < margin ∧
      ∀ {n : ℕ}, n ≤ maxCount → ∀ (placed : Fin n → Atom P) (B : HalfOpenLatticeBox 3)
        (start : ℤ) (k height : ℕ),
        (∀ j, (placed j).height = k) → inventoryCharge M i (indexedArrayInventory placed) = 0 →
        lower ≤ k → k + upper ≤ height → (M : ℕ) ∣ height →
        (∀ j, (room : ℤ) ≤ B.upper j - B.lower j) →
        (∀ j, (M : ℤ) ∣ B.upper j - B.lower j) →
        (∀ j t, B.lower t + (margin : ℤ) ≤ (arrayFootprint i (placed j) scale).lower t ∧
          (arrayFootprint i (placed j) scale).upper t + (margin : ℤ) ≤ B.upper t) →
        Pairwise (fun j t => (arrayFootprint i (placed j) scale).SeparatedBy
          (arrayFootprint i (placed t) scale) (margin : ℤ)) →
        ∃ R : GroupedArrayTopExports P M i upper bound (start + (k : ℤ)) (start + (height : ℤ))
            (B.finsetCells \ arrayRowBase i scale placed),
          FiniteRegionTiling P (extrudedRegion i start height B.finsetCells \
            (arrayOutputTail Finset.univ i scale start height placed ∪ R.region)) := by
  classical
  obtain ⟨lower, upper, hLower, hUpper, compile⟩ :=
    hP.exists_positiveLiteralCohortConverter_threshold_four M hM
  obtain ⟨c, d, _, hcd, _, _, hc, hd, _, _, _⟩ := exists_auxiliaryBarScales M upper
  obtain ⟨aMin, hMin, fill⟩ := exists_uniform_auxiliaryCap_primitiveCover M c d hcd upper hc hd
  refine ⟨lower, upper, aMin, hLower, hUpper, hMin, ?_⟩
  intro scale hScaleMin hScale maxCount
  obtain ⟨fat, margin, bound, _, hMargin, fill⟩ := fill 1 maxCount (scale * (M : ℕ))
  refine ⟨margin, max lower fat, bound, hMargin, ?_⟩
  intro n hn placed B start k height hHeight hNeutral hFront hRear hPeriod hRoom hDiv hInside hSep
  let A := arrayRowBase i scale placed
  have hA : A ⊆ B.finsetCells := by
    intro u hu
    obtain ⟨j, _, hj⟩ := Finset.mem_biUnion.mp hu
    apply (B.mem_finsetCells_iff u).mpr
    intro t
    have hw := ((arrayFootprint i (placed j) scale).mem_finsetCells_iff u).mp hj t
    have hI := hInside j t
    have hm : (0 : ℤ) ≤ margin := Int.natCast_nonneg _
    omega
  have hCoreLower (j : Fin 3) : (lower : ℤ) ≤ B.upper j - B.lower j :=
    (Int.ofNat_le.mpr (le_max_left lower fat)).trans (hRoom j)
  have hOrdered (j : Fin 3) : B.lower j ≤ B.upper j := by have h := hCoreLower j; omega
  let core : CohortCoreCover M lower B.finsetCells :=
    CohortCoreCover.ofIndexed (fun _ : Unit => B) (fun _ => hCoreLower)
      (fun _ => ⟨0, fun j _ => hDiv j⟩) (fun t s h => (h (Subsingleton.elim t s)).elim) (by simp)
  have hAZero : finiteRegionCharge (periodPalette M) A = 0 :=
    arrayRowBase_periodCharge_eq_zero M i scale placed (hLower.trans_le hFront) hScale hHeight hNeutral
      (fun _ _ hn => (hSep hn).disjoint_finsetCells (Int.natCast_nonneg _))
  have hBZero := (B.exists_periodBarTiling M 0 hOrdered (hDiv 0)).charge_eq_zero
  have hZero : finiteRegionCharge (auxiliaryBarPalette M c d) (B.finsetCells \ A) = 0 := by
    apply (auxiliaryBarPalette_zeroCharge_iff M c d hcd _).mpr
    rw [finiteRegionCharge_sdiff_of_subset _ _ _ hA, hBZero, hAZero, sub_zero]
  let cells (_ : Unit) := B
  let holes (_ : Unit) : Finset (Fin n) := Finset.univ
  let hole (_ : Unit) (j : Fin n) := arrayFootprint i (placed j) scale
  have hCells : cohortPuncturedCells cells holes hole = B.finsetCells \ A := by
    simp [cohortPuncturedCells, cells, holes, hole, A, arrayRowBase]
  obtain ⟨cover⟩ := fill cells holes hole (by simp) (fun _ => by simpa [holes] using hn)
    (fun t s h => (h (Subsingleton.elim t s)).elim)
    (fun _ j => (Int.ofNat_le.mpr (le_max_right lower fat)).trans (hRoom j))
    (fun _ j _ t => by
      change (aMin : ℤ) ≤ (arrayFootprint i (placed j) scale).upper t - _ ∧ _
      rw [arrayFootprint_width]
      have ht : 1 ≤ (deleteAxisBox i (placed j).tile.val t : ℕ) := (deleteAxisBox i (placed j).tile.val t).pos
      have hT : (deleteAxisBox i (placed j).tile.val t : ℕ) ≤ (M : ℕ) :=
        Nat.le_of_dvd M.pos (hM (placed j).tile.val (placed j).tile.property (i.succAbove t))
      exact ⟨Int.ofNat_le.mpr (hScaleMin.trans (by simpa only [mul_one] using Nat.mul_le_mul_left scale ht)),
        Int.ofNat_le.mpr (Nat.mul_le_mul_left scale hT)⟩)
    (fun _ j _ t => hInside j t) (fun _ _ _ _ _ hj => hSep hj)
    () (fun t => by cases t; exact Relation.ReflTransGen.refl) (hCells.symm ▸ hZero)
  let U : AuxiliaryBasePrimitiveCover M upper bound ((∅ ∪ B.finsetCells) \ A) :=
    cover.castRegion (hCells.trans (by rw [Finset.empty_union]))
  have hFront' : (lower : ℤ) ≤ k := Int.ofNat_le.mpr hFront
  have hRear' : (k : ℤ) + (upper : ℤ) ≤ height := by exact_mod_cast hRear
  obtain ⟨exports, hSupport, hApart, hContain, hTile, hCharge⟩ :=
    compile i start (start + (k : ℤ)) height bound B.finsetCells ∅ B.finsetCells A core U
      (by omega) (by omega)
      hPeriod (by simp) (by simp) (by simpa using hA)
      (by simpa using FiniteRegionTiling.empty (deleteAxisPalette P i))
  have hOut := row_literalTail_eq i scale height start placed hHeight (by omega)
  have hEmpty : literalPrefixRegion i start (start + (k : ℤ)) ∅ = ∅ := by
    ext u
    simp [literalPrefixRegion, mem_extrudedRegion]
  rw [hEmpty, Finset.empty_union, hOut] at hTile
  have hUpperBase : (∅ ∪ B.finsetCells) \ A = B.finsetCells \ A := by rw [Finset.empty_union]
  let R : GroupedArrayTopExports P M i upper bound (start + (k : ℤ)) (start + (height : ℤ))
      (B.finsetCells \ A) :=
    ⟨U.castRegion hUpperBase, exports, hSupport, hApart, by simpa using hContain, by simpa using hCharge⟩
  exact ⟨R, hTile⟩

end ContinuousRectangleTilings.ProjectedArray

