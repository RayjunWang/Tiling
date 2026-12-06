import Theorems.RectangleTilingsActualSingleMoveBlockGeometry
import Theorems.RectangleTilingsRecodingGroupClips

/-! Read the actual input and translated output cut boxes in the
movie-first chart. The two time contacts and their guaranteed gap
follow from the literal slot length. -/

set_option autoImplicit false
set_option maxHeartbeats 4500000
noncomputable section

namespace ContinuousRectangleTilings.PeriodicMovieClip

variable {M : ℕ+} {movie : Fin 4}

theorem singleMove_movieFirstEndpoints (source : PeriodicMovieClip M movie)
    (shift : Site 3) (A : HalfOpenLatticeBox 3) (time : ℤ) (height before after : ℕ)
    (minimum bound gap depth : ℕ)
    (hTime : before + after + gap ≤ height)
    (hBefore : minimum ≤ before ∧ before ≤ bound)
    (hAfter : minimum ≤ after ∧ after ≤ bound)
    (hWidth : ∀ j ≠ source.normal, (minimum : ℤ) ≤ source.footprint.upper j - source.footprint.lower j ∧
      source.footprint.upper j - source.footprint.lower j ≤ (bound : ℤ))
    (hMargin : ∀ j ≠ source.normal,
      A.lower j + (depth : ℤ) ≤ source.footprint.lower j ∧
      source.footprint.upper j + (depth : ℤ) ≤ A.upper j)
    (hMoved : ∀ j ≠ source.normal,
      A.lower j + (depth : ℤ) ≤ (source.footprint.translate shift).lower j ∧
      (source.footprint.translate shift).upper j + (depth : ℤ) ≤ A.upper j) :
    let axis := source.normal
    let e := phaseMovieFirstEquiv movie axis
    let f := phaseLateralEquiv movie axis e (phaseMovieFirstEquiv_spec movie axis)
    let B := phaseLateralBox A axis f
    let L := source.atFace time before
    let R := (source.translateFootprint shift).atFace (time + (height : ℤ) - (after : ℤ)) after
    let input := (projectedLatticeBox L.box source.axis).reindex e
    let output := (projectedLatticeBox R.box source.axis).reindex e
    input.SeparatedBy output (gap : ℤ) ∧
    ∀ b : Bool, let H := if b then output else input
      (time ≤ H.lower 0 ∧ H.lower 0 ≤ H.upper 0 ∧ H.upper 0 ≤ time + (height : ℤ)) ∧
      (∀ j, (minimum : ℤ) ≤ H.upper j - H.lower j ∧ H.upper j - H.lower j ≤ (bound : ℤ)) ∧
      ((H.lower 0 = time ∨ (gap : ℤ) ≤ H.lower 0 - time) ∧
        (H.upper 0 = time + (height : ℤ) ∨ (gap : ℤ) ≤ time + (height : ℤ) - H.upper 0)) ∧
      ∀ j : Fin 2, B.lower j + (depth : ℤ) ≤ H.lower j.succ ∧
        H.upper j.succ + (depth : ℤ) ≤ B.upper j := by
  intro axis e f B L R input output
  have hIn : input = tailPrismBox time before (phaseLateralBox source.footprint axis f) :=
    projected_stationary_phase_movieFirst movie axis e (phaseMovieFirstEquiv_spec movie axis) time before source.footprint
  have hOut : output = tailPrismBox (time + (height : ℤ) - (after : ℤ)) after
      (phaseLateralBox (source.footprint.translate shift) axis f) :=
    projected_stationary_phase_movieFirst movie axis e (phaseMovieFirstEquiv_spec movie axis) _ _ _
  rw [hIn, hOut]
  have ht : ((before + after + gap : ℕ) : ℤ) ≤ (height : ℤ) := Int.ofNat_le.mpr hTime
  push_cast at ht
  have hN₁ : (minimum : ℤ) ≤ before := Int.ofNat_le.mpr hBefore.1
  have hB₁ : (before : ℤ) ≤ bound := Int.ofNat_le.mpr hBefore.2
  have hN₂ : (minimum : ℤ) ≤ after := Int.ofNat_le.mpr hAfter.1
  have hB₂ : (after : ℤ) ≤ bound := Int.ofNat_le.mpr hAfter.2
  constructor
  · refine ⟨0, Or.inl ?_⟩
    change time + (before : ℤ) + (gap : ℤ) ≤ time + (height : ℤ) - (after : ℤ)
    omega
  · intro b
    cases b
    · refine ⟨?_, ?_, ?_, ?_⟩
      · change time ≤ time ∧ time ≤ time + (before : ℤ) ∧ time + (before : ℤ) ≤ time + (height : ℤ)
        omega
      · intro j
        refine Fin.cases ?_ (fun k => ?_) j
        · change (minimum : ℤ) ≤ time + (before : ℤ) - time ∧ time + (before : ℤ) - time ≤ (bound : ℤ)
          omega
        · exact hWidth (axis.succAbove (f k)) (Fin.succAbove_ne _ _)
      · change (time = time ∨ _) ∧ (time + (before : ℤ) = time + (height : ℤ) ∨
          (gap : ℤ) ≤ time + (height : ℤ) - (time + (before : ℤ)))
        exact ⟨Or.inl rfl, Or.inr (by omega)⟩
      · intro j
        exact hMargin (axis.succAbove (f j)) (Fin.succAbove_ne _ _)
    · refine ⟨?_, ?_, ?_, ?_⟩
      · change time ≤ time + (height : ℤ) - (after : ℤ) ∧
          time + (height : ℤ) - (after : ℤ) ≤ time + (height : ℤ) - (after : ℤ) + (after : ℤ) ∧
          time + (height : ℤ) - (after : ℤ) + (after : ℤ) ≤ time + (height : ℤ)
        omega
      · intro j
        refine Fin.cases ?_ (fun k => ?_) j
        · change (minimum : ℤ) ≤ time + (height : ℤ) - (after : ℤ) + (after : ℤ) -
            (time + (height : ℤ) - (after : ℤ)) ∧
            time + (height : ℤ) - (after : ℤ) + (after : ℤ) - (time + (height : ℤ) - (after : ℤ)) ≤ (bound : ℤ)
          omega
        · let q := axis.succAbove (f k)
          have h := hWidth q (Fin.succAbove_ne _ _)
          change (minimum : ℤ) ≤ shift q + source.footprint.upper q - (shift q + source.footprint.lower q) ∧
            shift q + source.footprint.upper q - (shift q + source.footprint.lower q) ≤ (bound : ℤ)
          omega
      · change (time + (height : ℤ) - (after : ℤ) = time ∨ (gap : ℤ) ≤ time + (height : ℤ) - (after : ℤ) - time) ∧
          (time + (height : ℤ) - (after : ℤ) + (after : ℤ) = time + (height : ℤ) ∨ _)
        exact ⟨Or.inr (by omega), Or.inl (by omega)⟩
      · intro j
        exact hMoved (axis.succAbove (f j)) (Fin.succAbove_ne _ _)

end ContinuousRectangleTilings.PeriodicMovieClip
