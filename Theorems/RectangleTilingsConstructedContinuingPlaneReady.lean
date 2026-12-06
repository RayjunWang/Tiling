import Theorems.RectangleTilingsConstructedMoveContinuingFamily

/-! The actual rounded family is ready for the movie-first unary move.
Original source-to-grid correspondence transfers the literal endpoints;
positive widths come from nesting the unchanged raw rods. -/

set_option autoImplicit false
set_option maxHeartbeats 2300000
noncomputable section

namespace ContinuousRectangleTilings

open scoped Classical

theorem constructedContinuingPlane_geometry {ι : Type}
    (minimum height : ℕ) (hMinimum : 0 < minimum) (hHeight : minimum ≤ height)
    (time : ℤ) (A : HalfOpenLatticeBox 3) (axis : Fin 3) (f : Fin 2 ≃ Fin 2)
    (I : Finset ι) (raw E : ι → HalfOpenLatticeBox 3)
    (hRaw : ∀ p ∈ I, ∀ j, (minimum : ℤ) ≤ (raw p).upper j - (raw p).lower j)
    (hInner : ∀ p ∈ I, (raw p).IsNestedIn (E p))
    (hOuter : ∀ p ∈ I, (E p).IsNestedIn A)
    (hNonspan : ∀ p ∈ I, ∀ j ≠ axis, A.lower j < (E p).lower j ∨ (E p).upper j < A.upper j) :
    ∀ p ∈ I,
      let ambient := tailPrismBox time height (phaseLateralBox A axis f)
      let plate := tailPrismBox time height (phaseLateralBox (E p) axis f)
      plate.IsNestedIn ambient ∧ (∀ j, plate.lower j < plate.upper j) ∧
        ProjectedRodExterior.NonspanningTwo ambient plate := by
  intro p hp ambient plate
  have hH : (0 : ℤ) < height := Int.natCast_pos.mpr (hMinimum.trans_le hHeight)
  have hEPos (j : Fin 3) : (E p).lower j < (E p).upper j := by
    have h := hInner p hp j
    have hw := hRaw p hp j
    have hm := Int.natCast_pos.mpr hMinimum
    omega
  refine ⟨?_, ?_, ⟨1, 2, by decide, hNonspan p hp _ (Fin.succAbove_ne _ _), hNonspan p hp _ (Fin.succAbove_ne _ _)⟩⟩
  · intro j
    refine Fin.cases ?_ (fun k => hOuter p hp (axis.succAbove (f k))) j
    change time ≤ time ∧ time ≤ time + (height : ℤ) ∧ time + (height : ℤ) ≤ time + (height : ℤ)
    omega
  · intro j
    refine Fin.cases ?_ (fun k => hEPos (axis.succAbove (f k))) j
    change time < time + (height : ℤ)
    omega

theorem originalGrid_projectedEndpoints {ι : Type}
    (A : HalfOpenLatticeBox 3) (axis : Fin 3) (f : Fin 2 ≃ Fin 2)
    (mesh : ℕ) (basePhase : Site 3) (planePhase : Site 2)
    (hPhase : ∀ j : Fin 2, basePhase (axis.succAbove (f j)) = planePhase j)
    (I : Finset ι) (E : ι → HalfOpenLatticeBox 3)
    (hGrid : ∀ p ∈ I, ∀ j ≠ axis,
      (E p).lower j ∈ wallTrimmedGridCuts (A.lower j) (A.upper j) (basePhase j) mesh ∧
      (E p).upper j ∈ wallTrimmedGridCuts (A.lower j) (A.upper j) (basePhase j) mesh) :
    ∀ p ∈ I, ∀ j : Fin 2,
      (phaseLateralBox (E p) axis f).lower j ∈ wallTrimmedGridCuts
        ((phaseLateralBox A axis f).lower j) ((phaseLateralBox A axis f).upper j) (planePhase j) mesh ∧
      (phaseLateralBox (E p) axis f).upper j ∈ wallTrimmedGridCuts
        ((phaseLateralBox A axis f).lower j) ((phaseLateralBox A axis f).upper j) (planePhase j) mesh := by
  intro p hp j
  have h := hGrid p hp (axis.succAbove (f j)) (Fin.succAbove_ne _ _)
  rw [hPhase j] at h
  exact h

theorem originalGrid_projectedWindowAvoidance
    (A source destination : HalfOpenLatticeBox 3) (axis : Fin 3) (f : Fin 2 ≃ Fin 2)
    (mesh depth : ℕ) (basePhase : Site 3) (planePhase : Site 2)
    (hPhase : ∀ j : Fin 2, basePhase (axis.succAbove (f j)) = planePhase j)
    (hAvoid : ∀ b : Bool, let R := if b then destination else source
      ∀ j ≠ axis, ∀ q, q ∈ wallTrimmedGridCuts (A.lower j) (A.upper j) (basePhase j) mesh →
        q ≤ R.lower j - (depth : ℤ) ∨ R.upper j + (depth : ℤ) ≤ q) :
    ∀ b : Bool, let R := if b then destination else source
      ∀ j : Fin 2, ∀ q, q ∈ wallTrimmedGridCuts
        ((phaseLateralBox A axis f).lower j) ((phaseLateralBox A axis f).upper j) (planePhase j) mesh →
        q ≤ (phaseLateralBox R axis f).lower j - (depth : ℤ) ∨
          (phaseLateralBox R axis f).upper j + (depth : ℤ) ≤ q := by
  intro b R j q hq
  apply hAvoid b (axis.succAbove (f j)) (Fin.succAbove_ne _ _) q
  rw [hPhase j]
  exact hq

end ContinuousRectangleTilings
