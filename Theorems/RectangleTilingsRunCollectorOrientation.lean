import Theorems.RectangleTilingsActualDirectionalMovieChronology

/-! The original event/collector chronology determines every run's
inward emission direction before packets are chosen. -/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

def runTowardCollector (band : EventInterval) (collectorLo : ℤ) : Bool := decide (band.upper ≤ collectorLo)

/-- Left bands emit forwards, right bands backwards. The actual
boundary tags force cap-attached runs to face inward automatically. -/
theorem runTowardCollector_allowed
    (A B : HalfOpenLatticeBox 4) (movie : Fin 4) (band : EventInterval)
    (start finish lo : ℤ) (length padding : ℕ) (hLength : 0 < length)
    (hWithin : start ≤ lo ∧ lo + (length : ℤ) ≤ finish)
    (hClear : band.upper ≤ lo ∨ lo + (length : ℤ) ≤ band.lower)
    (hLow : if B.lower movie = A.lower movie then band.lower = start
      else band.lower + (padding : ℤ) ≤ B.lower movie)
    (hHigh : if B.upper movie = A.upper movie then band.upper = finish
      else B.upper movie + (padding : ℤ) ≤ band.upper) :
    if runTowardCollector band lo then B.upper movie ≠ A.upper movie else B.lower movie ≠ A.lower movie := by
  have hp : (0 : ℤ) < length := Int.natCast_pos.mpr hLength
  by_cases hLeft : band.upper ≤ lo
  · have hDir : runTowardCollector band lo = true := by simp [runTowardCollector, hLeft]
    rw [hDir]
    intro hTop
    rw [if_pos hTop] at hHigh
    omega
  · have hDir : runTowardCollector band lo = false := by simp [runTowardCollector, hLeft]
    rw [hDir]
    intro hBottom
    rw [if_pos hBottom] at hLow
    rcases hClear with h | h <;> omega

theorem runBandLower_le_band (A : HalfOpenLatticeBox 4) (movie : Fin 4) (bottom : ℕ) (band : EventInterval) :
    runBandLower A movie bottom band ≤ band.lower := by
  unfold runBandLower
  split <;> omega

theorem band_le_runBandUpper (A : HalfOpenLatticeBox 4) (movie : Fin 4) (top : ℕ) (band : EventInterval) :
    band.upper ≤ runBandUpper A movie top band := by
  unfold runBandUpper
  split <;> omega

/-- The checked collector's actual clearance supplies the raw band
dichotomy needed by the orientation selector. -/
theorem ActualDirectionalMovieChronology.run_orientation_allowed
    {P : Finset (Box 4)} {ι β : Type} {A : HalfOpenLatticeBox 4}
    {I : Finset ι} {B : ι → HalfOpenLatticeBox 4} {movie : Fin 4} {M : ℕ+}
    {kind : ι → DirectionalHoleKind movie} {bands : Finset β} {band : β → EventInterval}
    {bottom top length gap countBound : ℕ}
    (C : ActualDirectionalMovieChronology P A I B movie M kind bands band bottom top length gap countBound)
    (hLength : 0 < length) (p : ι) (b : β) (hb : b ∈ bands) (padding : ℕ)
    (hLow : if (B p).lower movie = A.lower movie then (band b).lower = A.lower movie + (bottom : ℤ)
      else (band b).lower + (padding : ℤ) ≤ (B p).lower movie)
    (hHigh : if (B p).upper movie = A.upper movie then (band b).upper = A.upper movie - (top : ℤ)
      else (B p).upper movie + (padding : ℤ) ≤ (band b).upper) :
    if runTowardCollector (band b) C.lo then (B p).upper movie ≠ A.upper movie
      else (B p).lower movie ≠ A.lower movie := by
  apply runTowardCollector_allowed A (B p) movie (band b)
    (A.lower movie + (bottom : ℤ)) (A.upper movie - (top : ℤ)) C.lo length padding hLength C.within
    ?_ hLow hHigh
  rcases C.run_clear b hb with h | h
  · exact Or.inr (by have hl := runBandLower_le_band A movie bottom (band b); omega)
  · exact Or.inl (by have hu := band_le_runBandUpper A movie top (band b); omega)

end ContinuousRectangleTilings
