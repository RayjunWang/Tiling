import Theorems.RectangleTilingsExactArrayIndex

/-! The central stage acts on the actual set of upward tracks. -/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings.ProjectedArray

variable {P : Finset (Box 4)} {movie : Fin 4} {scale : ℕ}

def ArrayBoundary.incrementSelected (selected : Finset (ArrayCarrier P)) (p : ArrayCarrier P) : ℕ :=
  if p ∈ selected then p.1.val movie else 0

/-- Reflect the selected set directly in the two physical interfaces:
the copied keys and positions agree and each selected normal side is
filled by one original tile repeated over its array footprint. -/
theorem TwoAxisCondition.exists_periodicRoom_selectedArrayUpdates_four (hP : TwoAxisCondition P)
    (movie : Fin 4) :
    ∃ D : ℕ, 0 < D ∧ ∀ (M : ℕ+) (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)),
      D ≤ (M : ℕ) → ∃ minimum : ℕ, 0 < minimum ∧
      ∀ scale : ℕ, minimum ≤ scale → ∀ maxCount : ℕ, ∃ gap room : ℕ,
        ∀ (B : HalfOpenLatticeBox 3) (A : ArrayBoundary P movie scale)
          (selected : Finset (ArrayCarrier P)) (start : ℤ) (H : ℕ),
        (∀ j, (room : ℤ) ≤ B.upper j - B.lower j) →
        (∀ j, (M : ℤ) ∣ B.upper j - B.lower j) →
        A.carriers.card ≤ maxCount →
        (∀ p ∈ A.carriers, ∀ j,
          B.lower j + (gap : ℤ) ≤ (arrayFootprint movie (A.atom p) scale).lower j ∧
          (arrayFootprint movie (A.atom p) scale).upper j + (gap : ℤ) ≤ B.upper j) →
        ((A.carriers : Set (ArrayCarrier P)).Pairwise fun p q =>
          (arrayFootprint movie (A.atom p) scale).SeparatedBy
            (arrayFootprint movie (A.atom q) scale) (gap : ℤ)) →
        (M : ℕ) ∣ H → 2 * (M : ℕ) ≤ H →
        (∀ p ∈ A.carriers, A.height p < (M : ℕ)) →
        PositiveArrayStage B.finsetCells A (A.upwardBy (ArrayBoundary.incrementSelected (movie := movie) selected))
          ∅ start H := by
  obtain ⟨D, hD, hRoom⟩ := exists_periodicRoom_arrayUpdates_four hP movie
  refine ⟨D, hD, fun M hM hDM => ?_⟩
  obtain ⟨minimum, hMin, hRoom⟩ := hRoom M hM hDM
  refine ⟨minimum, hMin, fun scale hs maxCount => ?_⟩
  obtain ⟨gap, room, hFill⟩ := hRoom scale hs maxCount
  refine ⟨gap, room, ?_⟩
  intro B A selected start H hWidth hPeriod hCount hMargin hSeparated hH hLength hHeight
  apply hFill B A _ start H hWidth hPeriod hCount hMargin hSeparated hH
  · intro p hp
    have hSide := Nat.le_of_dvd M.pos (hM p.1.val p.1.property movie)
    have h := hHeight p hp
    by_cases hi : p ∈ selected <;> simp only [ArrayBoundary.incrementSelected, hi, if_true, if_false] <;> omega
  · intro p _
    by_cases hi : p ∈ selected <;> simp [ArrayBoundary.incrementSelected, hi]

end ContinuousRectangleTilings.ProjectedArray

