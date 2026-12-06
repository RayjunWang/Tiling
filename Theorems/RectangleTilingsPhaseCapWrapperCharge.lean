import Theorems.RectangleTilingsPeriodicProcessorDomain
import Theorems.RectangleTilingsDirectionalFreeCollector

/-! Exact projected charge of a wrapper containing both processor caps. -/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

def phaseCapCells (B : HalfOpenLatticeBox 3) (axis : Fin 3) (lo hi : ℤ) : Finset (Site 3) :=
  (B.axisSlab axis (B.lower axis) lo).finsetCells ∪ (B.axisSlab axis hi (B.upper axis)).finsetCells

theorem phaseCaps_partition (B : HalfOpenLatticeBox 3) (i : Fin 3) (lo hi : ℤ)
    (hL : B.lower i ≤ lo) (hM : lo ≤ hi) (hU : hi ≤ B.upper i) :
    let C := (B.axisSlab i lo hi).finsetCells
    Disjoint (phaseCapCells B i lo hi) C ∧ phaseCapCells B i lo hi ∪ C = B.finsetCells := by
  intro C
  have hLeft := B.axisSlab_finsetCells_disjoint i (B.lower i) lo hi
  have hRight := (B.axisSlab_finsetCells_disjoint i lo hi (B.upper i)).symm
  constructor
  · exact Finset.disjoint_union_left.mpr ⟨hLeft, hRight⟩
  · unfold phaseCapCells
    rw [Finset.union_right_comm]
    change ((B.axisSlab i (B.lower i) lo).finsetCells ∪ (B.axisSlab i lo hi).finsetCells) ∪
      (B.axisSlab i hi (B.upper i)).finsetCells = B.finsetCells
    rw [B.axisSlab_finsetCells_split i (B.lower i) lo hi hL hM,
      B.axisSlab_finsetCells_split i (B.lower i) hi (B.upper i) (hL.trans hM) hU,
      HalfOpenLatticeBox.axisSlab_eq_self]

/-- A period-long middle contributes zero projected charge. The whole
charge of an arbitrary-residue base therefore belongs to its two caps. -/
theorem TwoAxisCondition.phaseCaps_charge_eq_base_three {Q : Finset (Box 3)}
    (hQ : TwoAxisCondition Q) (M : ℕ) (hM : ∀ R ∈ Q, ∀ j, (R j : ℕ) ∣ M)
    (B : HalfOpenLatticeBox 3) (i : Fin 3) (lo hi : ℤ) (hB : ∀ j, B.lower j ≤ B.upper j)
    (hL : B.lower i ≤ lo) (hMid : lo ≤ hi) (hU : hi ≤ B.upper i)
    (hPeriod : (M : ℤ) ∣ hi - lo) :
    finiteRegionCharge Q (phaseCapCells B i lo hi) = finiteRegionCharge Q B.finsetCells := by
  let C := B.axisSlab i lo hi
  have hMidOrder (j : Fin 3) : C.lower j ≤ C.upper j := by
    by_cases hj : j = i
    · subst j
      simpa [C, HalfOpenLatticeBox.axisSlab] using hMid
    · simpa [C, HalfOpenLatticeBox.axisSlab, Function.update_of_ne hj] using hB j
  have hDvd : (M : ℤ) ∣ C.upper i - C.lower i := by simpa [C, HalfOpenLatticeBox.axisSlab] using hPeriod
  have hZero := hQ.finiteRegionCharge_periodicSide_three M hM C hMidOrder i hDvd
  obtain ⟨hDis, hUnion⟩ := phaseCaps_partition B i lo hi hL hMid hU
  rw [← hUnion, finiteRegionCharge_union _ _ _ hDis, hZero, add_zero]

/-- Cap charge and physical charge cancel even when the physical footprint
union is charged. The original physical holes are removed as whole sets.
Any part of a straight carrier in a cap is neutral by its transverse period. -/
theorem TwoAxisCondition.phaseCapWrapper_residual_charge_zero_three {Q : Finset (Box 3)}
    (hQ : TwoAxisCondition Q) (M : ℕ) (hM : ∀ R ∈ Q, ∀ j, (R j : ℕ) ∣ M)
    (B : HalfOpenLatticeBox 3) (i : Fin 3) (lo hi : ℤ) (hB : ∀ j, B.lower j ≤ B.upper j)
    (hL : B.lower i ≤ lo) (hMid : lo ≤ hi) (hU : hi ≤ B.upper i)
    (hPeriod : (M : ℤ) ∣ hi - lo)
    (middle physical foreign : Finset (Site 3))
    (hMiddle : middle ⊆ (B.axisSlab i lo hi).finsetCells)
    (hMiddleZero : finiteRegionCharge Q middle = 0)
    (hPhysical : physical ⊆ B.finsetCells)
    (hPhysicalZero : finiteRegionCharge Q (B.finsetCells \ physical) = 0)
    (hReserve : physical ∪ foreign ⊆ phaseCapCells B i lo hi ∪ middle)
    (hForeign : Disjoint physical foreign)
    (hForeignZero : finiteRegionCharge Q foreign = 0) :
    finiteRegionCharge Q ((phaseCapCells B i lo hi ∪ middle) \ (physical ∪ foreign)) = 0 := by
  have hCap := hQ.phaseCaps_charge_eq_base_three M hM B i lo hi hB hL hMid hU hPeriod
  have hDis := (phaseCaps_partition B i lo hi hL hMid hU).1.mono_right hMiddle
  have hH : finiteRegionCharge Q B.finsetCells = finiteRegionCharge Q physical := by
    rw [finiteRegionCharge_sdiff_of_subset _ _ _ hPhysical] at hPhysicalZero
    exact sub_eq_zero.mp hPhysicalZero
  rw [finiteRegionCharge_sdiff_of_subset _ _ _ hReserve,
    finiteRegionCharge_union _ _ _ hDis, finiteRegionCharge_union _ _ _ hForeign, hMiddleZero, hForeignZero,
    add_zero, add_zero, hCap, hH, sub_self]

end ContinuousRectangleTilings

