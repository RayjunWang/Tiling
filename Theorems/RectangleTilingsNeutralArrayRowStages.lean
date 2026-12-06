import Theorems.RectangleTilingsThreeStageArrayMovie

/-! Positive prescribed neutral rows in either movie direction. -/

set_option autoImplicit false
set_option maxHeartbeats 2500000
noncomputable section

namespace ContinuousRectangleTilings.ProjectedArray

open scoped BigOperators

variable {P : Finset (Box 4)}

/-- A row with zero footprint charge can be born or consumed at any
sufficiently interior literal height. The same placed base anchors work
in both orientations, and the actual emitted prisms remain available. -/
theorem exists_positivePrescribedNeutralArrayRowStages_four
    (hP : TwoAxisCondition P) (M : ℕ+) (movie : Fin 4)
    (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)) :
    ∃ pad upper minScale : ℕ, 0 < pad ∧ 0 < upper ∧ 0 < minScale ∧
    ∀ scale : ℕ, minScale ≤ scale → Nat.ModEq (M : ℕ) scale 1 →
    ∀ maxCount : ℕ, ∃ gap room bound : ℕ, 0 < gap ∧
    ∀ {n : ℕ}, n ≤ maxCount → ∀ (a : Fin n → Atom P) (B : HalfOpenLatticeBox 3)
      (start : ℤ) (k H : ℕ),
      (∑ j, footprintCharge M movie (a j)) = 0 →
      pad ≤ k → k + pad ≤ H → (M : ℕ) ∣ H →
      (∀ j, (room : ℤ) ≤ B.upper j - B.lower j) →
      (∀ j, (M : ℤ) ∣ B.upper j - B.lower j) →
      (∀ j t, B.lower t + (gap : ℤ) ≤ (arrayFootprint movie (a j) scale).lower t ∧
        (arrayFootprint movie (a j) scale).upper t + (gap : ℤ) ≤ B.upper t) →
      (Pairwise fun j t => (arrayFootprint movie (a j) scale).SeparatedBy
        (arrayFootprint movie (a t) scale) (gap : ℤ)) →
      (∃ A : ArrayBoundary P movie scale,
        ∃ R : GroupedArrayTopExports P M movie upper bound (start + (k : ℤ)) (start + (H : ℤ))
          (B.finsetCells \ arrayRowBase movie scale a),
        A.carriers.card = n ∧
        (∀ j, ((a j).tile, (a j).anchor) ∈ A.carriers ∧ A.height ((a j).tile, (a j).anchor) = k) ∧
        PositiveArrayStage B.finsetCells (ArrayBoundary.empty P movie scale) A R.region start H) ∧
      (∃ A : ArrayBoundary P movie scale,
        ∃ R : GroupedArrayTopExports P M movie upper bound (start + ((H - k : ℕ) : ℤ)) (start + (H : ℤ))
          (B.finsetCells \ arrayRowBase movie scale a),
        A.carriers.card = n ∧
        (∀ j, ((a j).tile, (a j).anchor) ∈ A.carriers ∧ A.height ((a j).tile, (a j).anchor) = k) ∧
        PositiveArrayStage B.finsetCells A (ArrayBoundary.empty P movie scale)
          (reflectRegion movie (start + start + (H : ℤ)) R.region) start H) := by
  obtain ⟨lower, upper, minScale, hL, hU, hMin, build⟩ :=
    exists_positivePrescribedNeutralArrayBirth_four hP M movie hM
  let pad := max lower upper
  refine ⟨pad, upper, minScale, hL.trans_le (le_max_left _ _), hU, hMin, ?_⟩
  intro scale hScale hPScale maxCount
  obtain ⟨gap, room, bound, hGap, build⟩ := build scale hScale hPScale maxCount
  refine ⟨gap, room, bound, hGap, ?_⟩
  intro n hn a B start k H hCharge hLo hHi hPeriod hRoom hBPeriod hInside hApart
  let input (q : ℕ) (j : Fin n) := { a j with height := q }
  have hInterior (j : Fin n) : (arrayFootprint movie (a j) scale).finsetCells ⊆ B.finsetCells := by
    intro u hu
    have h := ((arrayFootprint movie (a j) scale).mem_finsetCells_iff u).mp hu
    apply (B.mem_finsetCells_iff u).mpr
    intro t
    have hb := hInside j t
    have hg := Int.natCast_nonneg gap
    exact ⟨by have := (h t).1; omega, by have := (h t).2; omega⟩
  have birth (q : ℕ) (hFront : lower ≤ q) (hRear : q + upper ≤ H) :
      ∃ A : ArrayBoundary P movie scale,
        ∃ R : GroupedArrayTopExports P M movie upper bound (start + (q : ℤ)) (start + (H : ℤ))
          (B.finsetCells \ arrayRowBase movie scale a),
        A.carriers.card = n ∧ (∀ p ∈ A.carriers, A.height p = q) ∧
        (∀ j, ((a j).tile, (a j).anchor) ∈ A.carriers ∧ A.height ((a j).tile, (a j).anchor) = q) ∧
        PositiveArrayStage B.finsetCells (ArrayBoundary.empty P movie scale) A R.region start H := by
    have hc := neutral_row_of_footprintCharge_zero (movie := movie) M (input q) (fun _ => rfl) hCharge
    obtain ⟨R, hTile⟩ := build hn (input q) B start q H (fun _ => rfl) hc hFront hRear hPeriod hRoom hBPeriod
      hInside hApart
    have hDis : Pairwise fun p t : Fin n => Disjoint (arrayFootprint movie (input q p) scale).finsetCells
        (arrayFootprint movie (input q t) scale).finsetCells := by
      intro p r he
      exact (hApart he).disjoint_finsetCells (Int.natCast_nonneg _)
    obtain ⟨A, hCard, hMem, hHeight, hStage⟩ := positiveArrayBirthStage_of_prescribed (input q) B start R
      (hMin.trans_le hScale) (fun _ => rfl) (by omega) hInterior hDis hTile
    exact ⟨A, R, hCard, hHeight, fun j => ⟨(hMem j).1, hHeight _ (hMem j).1⟩, hStage⟩
  have hpL : lower ≤ pad := le_max_left _ _
  have hpU : upper ≤ pad := le_max_right _ _
  obtain ⟨A, R, hCount, _, hAtoms, hStage⟩ := birth k (hpL.trans hLo) (by omega)
  refine ⟨⟨A, R, hCount, hAtoms, hStage⟩, ?_⟩
  obtain ⟨D, S, hCountD, _, hAtomsD, hStageD⟩ := birth (H - k) (by omega) (by omega)
  refine ⟨D.timeReverse H, S, hCountD, ?_, ?_⟩
  · intro j
    have h := hAtomsD j
    refine ⟨h.1, ?_⟩
    rw [D.timeReverse_height_of_mem H h.1, h.2, Nat.sub_sub_self (by omega)]
  · simpa only [ArrayBoundary.timeReverse_empty] using hStageD.timeReverse

end ContinuousRectangleTilings.ProjectedArray

