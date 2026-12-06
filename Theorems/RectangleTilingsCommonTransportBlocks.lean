import Theorems.RectangleTilingsRoutedFatComplex
import Theorems.RectangleTilingsStageJoins

/-! Exact projected charge and positive lifting on common-transport blocks. -/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

open scoped BigOperators

/-- In three dimensions a single periodic side neutralizes a literal
box in the charge quotient, at every absolute coordinate phase. -/
theorem TwoAxisCondition.finiteRegionCharge_periodicSide_three {Q : Finset (Box 3)}
    (hQ : TwoAxisCondition Q) (M : ℕ) (hM : ∀ R ∈ Q, ∀ j, (R j : ℕ) ∣ M)
    (B : HalfOpenLatticeBox 3) (hB : ∀ j, B.lower j ≤ B.upper j) (time : Fin 3)
    (hPeriod : (M : ℤ) ∣ B.upper time - B.lower time) :
    finiteRegionCharge Q B.finsetCells = 0 := by
  let side := latticeBoxSideLengths B
  have hside : (side time : ℤ) = B.upper time - B.lower time :=
    Int.toNat_of_nonneg (sub_nonneg.mpr (hB time))
  have hn : M ∣ side time := by
    have h : (M : ℤ) ∣ (side time : ℤ) := hside.symm ▸ hPeriod
    exact_mod_cast h
  have hm := finiteRegionCharge_eq_boxFactorCharge Q B.lower side
  rw [runGeometryBox_sideLengths_eq B hB] at hm
  change finiteRegionCharge Q B.finsetCells = _ at hm
  rw [hm, boxFactorCharge]
  apply Finset.prod_eq_zero (Finset.mem_univ time)
  unfold intervalFactorCharge
  obtain ⟨f, hf⟩ := geometricFactor_dvd_of_dvd (chargeCoordinate Q time : RectangleChargeRing Q) hn
  rw [hf, hQ.singleAxisCharge_eq_zero time M hM, zero_mul, mul_zero]

/-- Full-height stationary boxes are individually neutral. Thus the
only charge to balance on this particular target block is the actual
bottom and top port inventory. -/
theorem TwoAxisCondition.commonTransportBlock_charge_zero {Q : Finset (Box 3)} {κ : Type*}
    (hQ : TwoAxisCondition Q) (M : ℕ) (hM : ∀ R ∈ Q, ∀ j, (R j : ℕ) ∣ M)
    (time : Fin 3) (B : HalfOpenLatticeBox 3) (hB : ∀ j, B.lower j ≤ B.upper j)
    (hBPeriod : (M : ℤ) ∣ B.upper time - B.lower time)
    (I : Finset κ) (E : κ → HalfOpenLatticeBox 3)
    (hE : ∀ k ∈ I, ∀ j, (E k).lower j ≤ (E k).upper j)
    (hPeriod : ∀ k ∈ I, (M : ℤ) ∣ (E k).upper time - (E k).lower time)
    (hSep : (I : Set κ).PairwiseDisjoint (fun k => (E k).finsetCells))
    (low high : Finset (Site 3))
    (hPorts : Disjoint low high) (hBal : finiteRegionCharge Q low + finiteRegionCharge Q high = 0) :
    let blocked := I.biUnion (fun k => (E k).finsetCells)
    Disjoint blocked (low ∪ high) → blocked ∪ (low ∪ high) ⊆ B.finsetCells →
    finiteRegionCharge Q (B.finsetCells \ (blocked ∪ (low ∪ high))) = 0 := by
  intro blocked hd hSub
  have hb := hQ.finiteRegionCharge_periodicSide_three M hM B hB time hBPeriod
  have hE0 : finiteRegionCharge Q blocked = 0 := by
    change finiteRegionCharge Q (I.biUnion fun k => (E k).finsetCells) = 0
    unfold finiteRegionCharge
    rw [Finset.sum_biUnion hSep]
    exact Finset.sum_eq_zero (fun k hk =>
      hQ.finiteRegionCharge_periodicSide_three M hM (E k) (hE k hk) time (hPeriod k hk))
  rw [finiteRegionCharge_sdiff_of_subset _ _ _ hSub, hb,
    finiteRegionCharge_union _ _ _ hd, hE0, zero_add,
    finiteRegionCharge_union _ _ _ hPorts, hBal, sub_self]

/-- After obtaining the positive projected filler on each block, stack
it on its own literal normal support. Adjacent supports may have
different port inventories. -/
theorem commonTransportBlocks_positive {P : Finset (Box 4)} {ι : Type*}
    (I : Finset ι) (i : Fin 4) (M : ℕ) (hM : ∀ R ∈ P, (R i : ℕ) ∣ M)
    (start : ι → ℤ) (len : ι → ℕ) (projected : ι → Finset (Site 3))
    (hLen : ∀ k ∈ I, M ∣ len k)
    (hSupport : ∀ k ∈ I, ∀ l ∈ I, k ≠ l →
      start k + (len k : ℤ) ≤ start l ∨ start l + (len l : ℤ) ≤ start k)
    (hFill : ∀ k ∈ I, FiniteRegionTiling (deleteAxisPalette P i) (projected k)) :
    FiniteRegionTiling P (I.biUnion (fun k => extrudedRegion i (start k) (len k) (projected k))) := by
  apply FiniteRegionTiling.biUnion
  · intro k hk l hl hkl
    apply Finset.disjoint_left.mpr
    intro u hu hv
    have h₁ := (mem_extrudedRegion _ _ _ _ _).mp hu
    have h₂ := (mem_extrudedRegion _ _ _ _ _).mp hv
    rcases hSupport k hk l hl hkl with h | h <;> omega
  · intro k hk
    exact (hFill k hk).extruded i (start k) (len k) (fun R hR => (hM R hR).trans (hLen k hk))

end ContinuousRectangleTilings
