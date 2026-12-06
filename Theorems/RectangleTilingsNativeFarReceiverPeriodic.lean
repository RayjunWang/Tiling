import Theorems.RectangleTilingsNativeTrackPositiveExterior
import Theorems.RectangleTilingsLargeBoxes

/-! Placement and period-neutrality of the actual far receiver. -/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

theorem nativeFarReceiver_nested_in_reservedBand (A outer : HalfOpenLatticeBox 3)
    (reverse : Bool) (height : ℕ) (hA : A.IsNestedIn outer)
    (hReserve : if reverse then (height : ℤ) ≤ A.lower 2 - outer.lower 2
      else (height : ℤ) ≤ outer.upper 2 - A.upper 2) :
    (nativeFarReceiver A reverse height).IsNestedIn outer := by
  intro j
  by_cases hj : j = 2
  · subst j
    have ha := hA 2
    cases reverse <;> simp [nativeFarReceiver, HalfOpenLatticeBox.axisSlab] at hReserve ⊢ <;> omega
  · simpa [nativeFarReceiver, HalfOpenLatticeBox.axisSlab, Function.update_of_ne hj] using hA j

theorem TwoAxisCondition.nativeFarReceiver_charge_zero
    {P : Finset (Box 3)} (hP : TwoAxisCondition P) (M height : ℕ)
    (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ M) (hHeight : M ∣ height)
    (A : HalfOpenLatticeBox 3) (hA : ∀ j, A.lower j ≤ A.upper j) (reverse : Bool) :
    finiteRegionCharge P (nativeFarReceiver A reverse height).finsetCells = 0 := by
  let B := nativeFarReceiver A reverse height
  have hNormal : B.upper 2 - B.lower 2 = (height : ℤ) := by
    cases reverse <;> simp [B, nativeFarReceiver, HalfOpenLatticeBox.axisSlab]
  have hB (j : Fin 3) : B.lower j ≤ B.upper j := by
    by_cases hj : j = 2
    · subst j
      have hn : (0 : ℤ) ≤ height := Int.natCast_nonneg _
      omega
    · simpa [B, nativeFarReceiver, HalfOpenLatticeBox.axisSlab, Function.update_of_ne hj] using hA j
  have hLength : latticeBoxSideLengths B 2 = height := by
    simp [latticeBoxSideLengths, hNormal]
  have hFactor := finiteRegionCharge_eq_boxFactorCharge P B.lower (latticeBoxSideLengths B)
  rw [runGeometryBox_sideLengths_eq B hB] at hFactor
  change finiteRegionCharge P B.finsetCells = _ at hFactor
  change finiteRegionCharge P B.finsetCells = 0
  rw [hFactor, boxFactorCharge]
  apply Finset.prod_eq_zero (Finset.mem_univ (2 : Fin 3))
  rw [hLength, intervalFactorCharge]
  have hd := geometricFactor_dvd_of_dvd (chargeCoordinate P 2 : RectangleChargeRing P) hHeight
  rw [hP.singleAxisCharge_eq_zero 2 M hM] at hd
  rw [zero_dvd_iff.mp hd, mul_zero]

/-- At a literal reserved phase, the positive unpunctured regular
receiver can be chosen with a large period-divisible depth. -/
theorem TwoAxisCondition.exists_nativeFarReceiver_periodicTiling
    {P : Finset (Box 3)} (hP : TwoAxisCondition P) (M : ℕ+) (minimum : ℕ)
    (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)) :
    ∃ cutoff height : ℕ, 0 < cutoff ∧ cutoff ≤ height ∧ minimum ≤ height ∧ (M : ℕ) ∣ height ∧
      ∀ (A outer : HalfOpenLatticeBox 3) (reverse : Bool), A.IsNestedIn outer →
      (∀ j ≠ (2 : Fin 3), (cutoff : ℤ) ≤ A.upper j - A.lower j) →
      (if reverse then (height : ℤ) ≤ A.lower 2 - outer.lower 2 else (height : ℤ) ≤ outer.upper 2 - A.upper 2) →
      (nativeFarReceiver A reverse height).IsNestedIn outer ∧
      FiniteRegionTiling P (nativeFarReceiver A reverse height).finsetCells := by
  obtain ⟨cutoff, hc, fill⟩ := exists_large_box_zero_charge_iff_tiling P
  let height := (M : ℕ) * (cutoff + minimum)
  have hOne : 1 ≤ (M : ℕ) := M.pos
  have hlen : cutoff + minimum ≤ height := by
    simpa only [height, one_mul] using Nat.mul_le_mul_right (cutoff + minimum) hOne
  have hcut : cutoff ≤ height := by omega
  have hMin : minimum ≤ height := by omega
  have hdvd : (M : ℕ) ∣ height := dvd_mul_right _ _
  refine ⟨cutoff, height, hc, hcut, hMin, hdvd, fun A outer s hA hWidth hReserve => ?_⟩
  refine ⟨nativeFarReceiver_nested_in_reservedBand A outer s height hA hReserve, ?_⟩
  apply (fill (nativeFarReceiver A s height) ?_).mp
  · exact hP.nativeFarReceiver_charge_zero M height hM hdvd A (fun j => (hA j).2.1) s
  · intro j
    by_cases hj : j = 2
    · subst j
      cases s <;> simp [nativeFarReceiver, HalfOpenLatticeBox.axisSlab, hcut]
    · simpa [nativeFarReceiver, HalfOpenLatticeBox.axisSlab, Function.update_of_ne hj] using hWidth j hj

/-- Allocate actual regular receivers in separated guard neighborhoods.
The common depth is fixed before the number of neighborhoods. -/
theorem TwoAxisCondition.exists_periodicNativeFarReceiverFamily
    {P : Finset (Box 3)} (hP : TwoAxisCondition P) (M : ℕ+) (minimum : ℕ)
    (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)) :
    ∃ cutoff height : ℕ, 0 < cutoff ∧ cutoff ≤ height ∧ minimum ≤ height ∧ (M : ℕ) ∣ height ∧
      ∀ {I : Type} [Fintype I] (A G : I → HalfOpenLatticeBox 3) (reverse : I → Bool),
      (Pairwise fun t u => Disjoint (G t).cells (G u).cells) →
      (∀ t, (A t).IsNestedIn (G t)) →
      (∀ t j, j ≠ (2 : Fin 3) → (cutoff : ℤ) ≤ (A t).upper j - (A t).lower j) →
      (∀ t, if reverse t then (height : ℤ) ≤ (A t).lower 2 - (G t).lower 2
        else (height : ℤ) ≤ (G t).upper 2 - (A t).upper 2) →
      let B (t : I) := nativeFarReceiver (A t) (reverse t) height
      (∀ t, (B t).IsNestedIn (G t)) ∧
      (Pairwise fun t u => Disjoint (B t).finsetCells (B u).finsetCells) ∧
      (∀ t u, Disjoint (A t).finsetCells (B u).finsetCells) ∧
      FiniteRegionTiling P (Finset.univ.biUnion (fun t => (B t).finsetCells)) := by
  obtain ⟨cutoff, height, hg, hc, hm, hd, place⟩ := hP.exists_nativeFarReceiver_periodicTiling M minimum hM
  refine ⟨cutoff, height, hg, hc, hm, hd, fun {I} _ A G reverse hSep hA hWidth hFit => ?_⟩
  intro B
  have hEach (t : I) := place (A t) (G t) (reverse t) (hA t) (hWidth t) (hFit t)
  have hGuard {t u : I} (ht : t ≠ u) : Disjoint (G t).finsetCells (G u).finsetCells := by
    apply Finset.disjoint_left.mpr
    intro x ht' hu'
    exact Set.disjoint_left.mp (hSep ht) (((G t).mem_finsetCells_iff x).mp ht')
      (((G u).mem_finsetCells_iff x).mp hu')
  have hB : Pairwise (fun t u => Disjoint (B t).finsetCells (B u).finsetCells) :=
    fun _ _ htu => (hGuard htu).mono (hEach _).1.finsetCells_subset (hEach _).1.finsetCells_subset
  refine ⟨fun t => (hEach t).1, hB, ?_, ?_⟩
  · intro t u
    by_cases h : t = u
    · subst u; exact nativeFarReceiver_disjoint (A t) (reverse t) height
    · exact (hGuard h).mono (hA t).finsetCells_subset (hEach u).1.finsetCells_subset
  · classical
    apply FiniteRegionTiling.biUnion Finset.univ (fun t => (B t).finsetCells)
    · intro t _ u _ htu
      exact hB htu
    · exact fun t _ => (hEach t).2

end ContinuousRectangleTilings
