import Theorems.RectangleTilingsActiveCollectorSeedCompiler

/-! Select every central target budget and the common projected spine/grid
budget internally. Early packet clearances precede all physical bounds and
global counts. Later source positions consume one sourceGuard and ambient size. -/

set_option autoImplicit false
set_option maxHeartbeats 14000000
noncomputable section
namespace ContinuousRectangleTilings
open scoped Classical

structure ParkedCollectorCenterBudget (P : Finset (Box 4)) (M : ℕ+) (movie : Fin 4)
    (cutoff minimum capMinimum a oldBound pad physicalBound rawBound physicalCount sourceCount : ℕ)
    (K oldFat oldClear : Fin 3 → ℕ) where
  spineMinimum : ℕ
  spine_le : spineMinimum ≤ minimum
  cutoff_period : cutoff ≤ (M : ℕ)
  cap_pad : capMinimum ≤ pad
  compiler : ActiveCollectorSeedCompiler P cutoff
  fat : Fin 3 → ℕ
  clear : Fin 3 → ℕ
  late_positive : ∀ axis, 0 < fat axis ∧ 0 < clear axis
  budget : ∀ axis, GroupedPhaseBudget M a (K axis) (oldFat axis) (oldClear axis)
    (fat axis) (clear axis) oldBound (oldBound + 2 * Finset.univ.sup oldClear)
  numerics : MiddleCollectorNumerics P M movie cutoff oldBound pad physicalBound rawBound physicalCount
    sourceCount spineMinimum capMinimum (fun axis => (budget axis).C) (fun axis => (budget axis).mesh) oldClear
  target : ∀ axis : Fin 3, ∀ B : HalfOpenLatticeBox 3, ∀ stationary ports : Finset (Site 3),
    BoundaryGroupedBlockData minimum (middleCollectorNativeCount physicalCount) (2 * sourceCount) 1 oldBound
      (oldClear axis) (budget axis).C (budget axis).mesh (oldBound + 2 * Finset.univ.sup oldClear) B stationary ports →
    finiteRegionCharge (phaseTargetBlockPalette P movie axis) (B.finsetCells \ (stationary ∪ ports)) = 0 →
    FiniteRegionTiling (phaseTargetBlockPalette P movie axis) (B.finsetCells \ (stationary ∪ ports))

theorem TwoAxisCondition.exists_uniformParkedCollectorCenterBudget_four {P : Finset (Box 4)}
    (hP : TwoAxisCondition P) (movie : Fin 4) :
    ∃ D cutoff : ℕ, 0 < D ∧ 0 < cutoff ∧ cutoff ≤ D ∧
    ∀ (M : ℕ+) (_hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)), D ≤ (M : ℕ) →
    ∃ minimum : ℕ, 0 < minimum ∧ ∀ a : ℕ, minimum ≤ a → Nat.ModEq (M : ℕ) a 1 →
    ∃ capMinimum : ℕ, 0 < capMinimum ∧
    ∀ oldBound pad : ℕ, capMinimum ≤ pad →
    ∃ K oldFat oldClear : Fin 3 → ℕ, (∀ axis, 0 < oldFat axis ∧ 0 < oldClear axis) ∧
    ∀ physicalBound rawBound physicalCount sourceCount : ℕ,
    Nonempty (ParkedCollectorCenterBudget P M movie cutoff minimum capMinimum a oldBound pad
      physicalBound rawBound physicalCount sourceCount K oldFat oldClear) := by
  obtain ⟨cutoff, hCutoff, compiler⟩ := hP.exists_activeCollectorSeedCompiler
  obtain ⟨dt, hdt, targetStart⟩ := hP.exists_groupedTargetBlockFamily_four movie
  obtain ⟨dn, hdn, numericStart⟩ := hP.exists_uniformMiddleCollectorNumerics_four movie
  let D := max cutoff (max dt dn)
  refine ⟨D, cutoff, hCutoff.trans_le (le_max_left _ _), hCutoff, le_max_left _ _, ?_⟩
  intro M hM hDM
  have hCM : cutoff ≤ (M : ℕ) := (le_max_left _ _).trans hDM
  have hTM : dt ≤ (M : ℕ) := ((le_max_left _ _).trans (le_max_right _ _)).trans hDM
  have hNM : dn ≤ (M : ℕ) := ((le_max_right _ _).trans (le_max_right _ _)).trans hDM
  obtain ⟨mt, hmt, targetBase⟩ := targetStart M hM hTM
  obtain ⟨mn, hmn, numericBase⟩ := numericStart M hM hNM
  let minimum := max mt mn
  refine ⟨minimum, hmt.trans_le (le_max_left _ _), ?_⟩
  intro a ha haM
  obtain ⟨capMinimum, fineMinimum, hCap, _hFine, selectNumeric⟩ :=
    numericBase a ((le_max_right _ _).trans ha) haM
  refine ⟨capMinimum, hCap, ?_⟩
  intro oldBound pad hPad
  obtain ⟨K, oldFat, oldClear, hEarly, selectTarget⟩ :=
    targetBase a ((le_max_left _ _).trans ha) haM 1 oldBound
  refine ⟨K, oldFat, oldClear, hEarly, ?_⟩
  intro physicalBound rawBound physicalCount sourceCount
  obtain ⟨fat, clear, hLate, budget, target⟩ :=
    selectTarget (middleCollectorNativeCount physicalCount) (2 * sourceCount) (oldBound + 2 * Finset.univ.sup oldClear)
  have hCell (axis : Fin 3) : 0 < (budget axis).C := by have h := (budget axis).coarse; omega
  obtain ⟨N⟩ := selectNumeric cutoff oldBound pad physicalBound rawBound physicalCount sourceCount
    (fun axis => (budget axis).C) (fun axis => (budget axis).mesh) oldClear hCell hPad
  refine ⟨{
    spineMinimum := mn
    spine_le := le_max_right _ _
    cutoff_period := hCM
    cap_pad := hPad
    compiler := compiler
    fat := fat
    clear := clear
    late_positive := hLate
    budget := budget
    numerics := N
    target := ?_ }⟩
  intro axis B stationary ports G hZero
  let Gsmall : BoundaryGroupedBlockData mt (middleCollectorNativeCount physicalCount) (2 * sourceCount)
      1 oldBound (oldClear axis) (budget axis).C (budget axis).mesh
      (oldBound + 2 * Finset.univ.sup oldClear) B stationary ports := {
    G with old_width := fun r j k =>
      ⟨(Int.ofNat_le.mpr (show mt ≤ minimum from le_max_left _ _)).trans (G.old_width r j k).1,
        (G.old_width r j k).2⟩ }
  exact target axis B stationary ports Gsmall hZero

end ContinuousRectangleTilings
