import Theorems.RectangleTilingsSingleMoveMovieFirstEndpoints

/-! Read the actual face, widths and protected tangent margins of a
parked collector terminal after projecting out its own normal. -/

set_option autoImplicit false
set_option maxHeartbeats 4300000
noncomputable section

namespace ContinuousRectangleTilings.PeriodicMovieClip

variable {M : ℕ+} {movie : Fin 4}

theorem parkedPhaseBox_geometry (X : PeriodicMovieClip M movie)
    (A : HalfOpenLatticeBox 3) (time : ℤ) (height minWidth maxWidth margin : ℕ) (upper : Bool)
    (hNest : X.footprint.IsNestedIn A)
    (hTime : time ≤ X.start ∧ X.start + (X.width : ℤ) ≤ time + (height : ℤ))
    (hFace : if upper then X.start + (X.width : ℤ) = time + (height : ℤ) else X.start = time)
    (hMovie : minWidth ≤ X.width ∧ X.width ≤ maxWidth)
    (hWidth : ∀ j ≠ X.normal, (minWidth : ℤ) ≤ X.footprint.upper j - X.footprint.lower j ∧
      X.footprint.upper j - X.footprint.lower j ≤ (maxWidth : ℤ))
    (hMargin : ∀ j ≠ X.normal, A.lower j + (margin : ℤ) ≤ X.footprint.lower j ∧
      X.footprint.upper j + (margin : ℤ) ≤ A.upper j) :
    let e := phaseMovieFirstEquiv movie X.normal
    let base := (projectedLatticeBox (extrudedBox movie time height A) X.axis).reindex e
    let old := (projectedLatticeBox X.box X.axis).reindex e
    old.IsNestedIn base ∧ (if upper then old.upper 0 = base.upper 0 else old.lower 0 = base.lower 0) ∧
    (∀ j, (minWidth : ℤ) ≤ old.upper j - old.lower j ∧ old.upper j - old.lower j ≤ (maxWidth : ℤ)) ∧
    (∀ j : Fin 2, base.lower j.succ + (margin : ℤ) ≤ old.lower j.succ ∧
      old.upper j.succ + (margin : ℤ) ≤ base.upper j.succ) := by
  intro e base old
  let f := phaseLateralEquiv movie X.normal e (phaseMovieFirstEquiv_spec movie X.normal)
  have hB : base = tailPrismBox time height (phaseLateralBox A X.normal f) :=
    projected_stationary_phase_movieFirst movie X.normal e (phaseMovieFirstEquiv_spec movie X.normal) time height A
  have hO : old = tailPrismBox X.start X.width (phaseLateralBox X.footprint X.normal f) :=
    projected_stationary_phase_movieFirst movie X.normal e (phaseMovieFirstEquiv_spec movie X.normal) X.start X.width X.footprint
  rw [hB, hO]
  constructor
  · intro j
    refine Fin.cases ?_ (fun k => ?_) j
    · change time ≤ X.start ∧ X.start ≤ X.start + (X.width : ℤ) ∧
        X.start + (X.width : ℤ) ≤ time + (height : ℤ)
      exact ⟨hTime.1, by omega, hTime.2⟩
    · exact hNest (X.normal.succAbove (f k))
  refine ⟨hFace, ?_, ?_⟩
  · intro j
    refine Fin.cases ?_ (fun k => ?_) j
    · have hLow := Int.ofNat_le.mpr hMovie.1
      have hHigh := Int.ofNat_le.mpr hMovie.2
      change (minWidth : ℤ) ≤ X.start + (X.width : ℤ) - X.start ∧
        X.start + (X.width : ℤ) - X.start ≤ (maxWidth : ℤ)
      omega
    · exact hWidth (X.normal.succAbove (f k)) (Fin.succAbove_ne _ _)
  · intro j
    exact hMargin (X.normal.succAbove (f j)) (Fin.succAbove_ne _ _)

end ContinuousRectangleTilings.PeriodicMovieClip
