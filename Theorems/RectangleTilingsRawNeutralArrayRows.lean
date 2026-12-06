import Theorems.RectangleTilingsPrescribedArrayBirth

/-! Expose the actual neutral-row covers before choosing upper ports. -/

set_option autoImplicit false
set_option maxHeartbeats 2700000
noncomputable section

namespace ContinuousRectangleTilings.ProjectedArray

open scoped BigOperators Classical

variable {P : Finset (Box 4)}

/-- Both literal covers are retained before any upper export is chosen.
The upper minimum is an independent input to the raw construction. -/
structure RawPrescribedNeutralArrayRow (M lower upper bound : ℕ) {n : ℕ}
    (movie : Fin 4) (scale : ℕ) (B : HalfOpenLatticeBox 3) (a : Fin n → Atom P) where
  lowerCover : CohortCoreCover M lower B.finsetCells
  upperCover : AuxiliaryBasePrimitiveCover M upper bound (B.finsetCells \ arrayRowBase movie scale a)

/-- Choose the desired upper primitive width before the scale and count.
The same prescribed physical array anchors admit both the raw upper
cover and the actual positive lower filling, without choosing any port. -/
theorem exists_rawPrescribedNeutralArrayRows_four (hP : TwoAxisCondition P) (M : ℕ+) (movie : Fin 4)
    (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)) (upper : ℕ) :
    ∃ lower minScale : ℕ, 0 < lower ∧ 0 < minScale ∧
    ∀ scale : ℕ, minScale ≤ scale → Nat.ModEq (M : ℕ) scale 1 →
    ∀ maxCount : ℕ, ∃ margin room bound : ℕ, 0 < margin ∧
    ∀ {n : ℕ}, n ≤ maxCount → ∀ (a : Fin n → Atom P) (B : HalfOpenLatticeBox 3) (k : ℕ),
      (∀ j, (a j).height = k) → inventoryCharge M movie (indexedArrayInventory a) = 0 → lower ≤ k →
      (∀ j, (room : ℤ) ≤ B.upper j - B.lower j) →
      (∀ j, (M : ℤ) ∣ B.upper j - B.lower j) →
      (∀ j t, B.lower t + (margin : ℤ) ≤ (arrayFootprint movie (a j) scale).lower t ∧
        (arrayFootprint movie (a j) scale).upper t + (margin : ℤ) ≤ B.upper t) →
      Pairwise (fun j t => (arrayFootprint movie (a j) scale).SeparatedBy
        (arrayFootprint movie (a t) scale) (margin : ℤ)) →
      ∃ raw : RawPrescribedNeutralArrayRow (M : ℕ) lower upper bound movie scale B a,
        ∀ start : ℤ, FiniteRegionTiling P (extrudedRegion movie start k B.finsetCells) := by
  classical
  obtain ⟨lower, hLower, fillLower⟩ := CohortCoreCover.exists_originalPrefix_threshold hP
  obtain ⟨c, d, _, hcd, _, _, hc, hd, _, _, _⟩ := exists_auxiliaryBarScales M upper
  obtain ⟨aMin, hMin, fill⟩ := exists_uniform_auxiliaryCap_primitiveCover M c d hcd upper hc hd
  refine ⟨lower, aMin, hLower, hMin, ?_⟩
  intro scale hScaleMin hScale maxCount
  obtain ⟨fat, margin, bound, _, hMargin, fill⟩ := fill 1 maxCount (scale * (M : ℕ))
  refine ⟨margin, max lower fat, bound, hMargin, ?_⟩
  intro n hn a B k hHeight hNeutral hFront hRoom hDiv hInside hSep
  let A := arrayRowBase movie scale a
  have hA : A ⊆ B.finsetCells := by
    intro u hu
    obtain ⟨j, _, hj⟩ := Finset.mem_biUnion.mp hu
    apply (B.mem_finsetCells_iff u).mpr
    intro t
    have hw := ((arrayFootprint movie (a j) scale).mem_finsetCells_iff u).mp hj t
    have hI := hInside j t
    have hm : (0 : ℤ) ≤ margin := Int.natCast_nonneg _
    omega
  have hCoreLower (j : Fin 3) : (lower : ℤ) ≤ B.upper j - B.lower j :=
    (Int.ofNat_le.mpr (le_max_left lower fat)).trans (hRoom j)
  have hOrdered (j : Fin 3) : B.lower j ≤ B.upper j := by have h := hCoreLower j; omega
  let core : CohortCoreCover (M : ℕ) lower B.finsetCells :=
    CohortCoreCover.ofIndexed (fun _ : Unit => B) (fun _ => hCoreLower)
      (fun _ => ⟨0, fun j _ => hDiv j⟩) (fun t s h => (h (Subsingleton.elim t s)).elim) (by simp)
  have hAZero : finiteRegionCharge (periodPalette M) A = 0 :=
    arrayRowBase_periodCharge_eq_zero M movie scale a (hLower.trans_le hFront) hScale hHeight hNeutral
      (fun _ _ h => (hSep h).disjoint_finsetCells (Int.natCast_nonneg _))
  have hBZero := (B.exists_periodBarTiling M 0 hOrdered (hDiv 0)).charge_eq_zero
  have hZero : finiteRegionCharge (auxiliaryBarPalette M c d) (B.finsetCells \ A) = 0 := by
    apply (auxiliaryBarPalette_zeroCharge_iff M c d hcd _).mpr
    rw [finiteRegionCharge_sdiff_of_subset _ _ _ hA, hBZero, hAZero, sub_zero]
  let cells (_ : Unit) := B
  let holes (_ : Unit) : Finset (Fin n) := Finset.univ
  let hole (_ : Unit) (j : Fin n) := arrayFootprint movie (a j) scale
  have hCells : cohortPuncturedCells cells holes hole = B.finsetCells \ A := by
    simp [cohortPuncturedCells, cells, holes, hole, A, arrayRowBase]
  obtain ⟨cover⟩ := fill cells holes hole (by simp) (fun _ => by simpa [holes] using hn)
    (fun t s h => (h (Subsingleton.elim t s)).elim)
    (fun _ j => (Int.ofNat_le.mpr (le_max_right lower fat)).trans (hRoom j))
    (fun _ j _ t => by
      change (aMin : ℤ) ≤ (arrayFootprint movie (a j) scale).upper t - _ ∧ _
      rw [arrayFootprint_width]
      have ht : 1 ≤ (deleteAxisBox movie (a j).tile.val t : ℕ) := (deleteAxisBox movie (a j).tile.val t).pos
      have hT : (deleteAxisBox movie (a j).tile.val t : ℕ) ≤ (M : ℕ) :=
        Nat.le_of_dvd M.pos (hM (a j).tile.val (a j).tile.property (movie.succAbove t))
      exact ⟨Int.ofNat_le.mpr (hScaleMin.trans (by simpa only [mul_one] using Nat.mul_le_mul_left scale ht)),
        Int.ofNat_le.mpr (Nat.mul_le_mul_left scale hT)⟩)
    (fun _ j _ t => hInside j t) (fun _ _ _ _ _ hj => hSep hj)
    () (fun t => by cases t; exact Relation.ReflTransGen.refl) (hCells.symm ▸ hZero)
  let U : AuxiliaryBasePrimitiveCover (M : ℕ) upper bound (B.finsetCells \ A) := cover.castRegion hCells
  exact ⟨⟨core, U⟩, fun start => fillLower M hM B.finsetCells core movie start k hFront⟩

end ContinuousRectangleTilings.ProjectedArray
