import Theorems.RectangleTilingsWaitingArrayRooms

/-! Compile an indexed collection of actual arrays in its neutral strip. -/

set_option autoImplicit false
set_option maxHeartbeats 2200000
noncomputable section

namespace ContinuousRectangleTilings.ProjectedArray

open scoped BigOperators

variable {P : Finset (Box 4)}

/-- The prescribed-row compiler also applies to any actual index subset.
All exported prisms and carrier keys remain readable with their original
indices. -/
theorem exists_positiveIndexedNeutralArrayRowStages_four
    (hP : TwoAxisCondition P) (M : ℕ+) (movie : Fin 4)
    (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)) :
    ∃ pad upper minScale : ℕ, 0 < pad ∧ 0 < upper ∧ 0 < minScale ∧
    ∀ scale : ℕ, minScale ≤ scale → Nat.ModEq (M : ℕ) scale 1 →
    ∀ maxCount : ℕ, ∃ gap room bound : ℕ, 0 < gap ∧
    ∀ {ι : Type} (I : Finset ι), I.card ≤ maxCount →
    ∀ (a : ι → Atom P) (B : HalfOpenLatticeBox 3) (start : ℤ) (k H : ℕ),
      (∑ j ∈ I, footprintCharge M movie (a j)) = 0 →
      pad ≤ k → k + pad ≤ H → (M : ℕ) ∣ H →
      (∀ j, (room : ℤ) ≤ B.upper j - B.lower j) →
      (∀ j, (M : ℤ) ∣ B.upper j - B.lower j) →
      (∀ j ∈ I, ∀ t, B.lower t + (gap : ℤ) ≤ (arrayFootprint movie (a j) scale).lower t ∧
        (arrayFootprint movie (a j) scale).upper t + (gap : ℤ) ≤ B.upper t) →
      ((I : Set ι).Pairwise fun j t => (arrayFootprint movie (a j) scale).SeparatedBy
        (arrayFootprint movie (a t) scale) (gap : ℤ)) →
      let e : Fin I.card ≃ ↥I := I.equivFin.symm
      let portsBase := B.finsetCells \ arrayRowBase movie scale (fun j => a (e j).val)
      (∃ A : ArrayBoundary P movie scale,
        ∃ R : GroupedArrayTopExports P M movie upper bound (start + (k : ℤ)) (start + (H : ℤ)) portsBase,
        A.carriers.card = I.card ∧
        (∀ j ∈ I, ((a j).tile, (a j).anchor) ∈ A.carriers ∧ A.height ((a j).tile, (a j).anchor) = k) ∧
        PositiveArrayStage B.finsetCells (ArrayBoundary.empty P movie scale) A R.region start H) ∧
      (∃ A : ArrayBoundary P movie scale,
        ∃ R : GroupedArrayTopExports P M movie upper bound (start + ((H - k : ℕ) : ℤ))
          (start + (H : ℤ)) portsBase,
        A.carriers.card = I.card ∧
        (∀ j ∈ I, ((a j).tile, (a j).anchor) ∈ A.carriers ∧ A.height ((a j).tile, (a j).anchor) = k) ∧
        PositiveArrayStage B.finsetCells A (ArrayBoundary.empty P movie scale)
          (reflectRegion movie (start + start + (H : ℤ)) R.region) start H) := by
  classical
  obtain ⟨pad, upper, minScale, hPad, hUpper, hMin, build⟩ :=
    exists_positivePrescribedNeutralArrayRowStages_four hP M movie hM
  refine ⟨pad, upper, minScale, hPad, hUpper, hMin, ?_⟩
  intro scale hScale hPhase maxCount
  obtain ⟨gap, room, bound, hGap, build⟩ := build scale hScale hPhase maxCount
  refine ⟨gap, room, bound, hGap, ?_⟩
  intro ι I hCount a B start k H hCharge hK hH hPeriod hRoom hSides hMargins hDis e portsBase
  let b (j : Fin I.card) := a (e j).val
  have hBCharge : (∑ j, footprintCharge M movie (b j)) = 0 := by
    change (∑ j, footprintCharge M movie (a (e j).val)) = 0
    rw [e.sum_comp (fun s : ↥I => footprintCharge M movie (a s.val))]
    exact (Finset.sum_attach I _).trans hCharge
  have hSep : Pairwise (fun j t => (arrayFootprint movie (b j) scale).SeparatedBy
      (arrayFootprint movie (b t) scale) (gap : ℤ)) := by
    intro j t he
    exact hDis (e j).property (e t).property (fun ht => he (e.injective (Subtype.ext ht)))
  obtain ⟨⟨A, R, hA, hReadA, hStageA⟩, ⟨D, S, hD, hReadD, hStageD⟩⟩ :=
    build hCount b B start k H hBCharge hK hH hPeriod hRoom hSides (fun j => hMargins _ (e j).property) hSep
  refine ⟨⟨A, R, hA, ?_, hStageA⟩, ⟨D, S, hD, ?_, hStageD⟩⟩
  · intro j hj
    simpa only [b, Equiv.apply_symm_apply] using hReadA (e.symm ⟨j, hj⟩)
  · intro j hj
    simpa only [b, Equiv.apply_symm_apply] using hReadD (e.symm ⟨j, hj⟩)

end ContinuousRectangleTilings.ProjectedArray

