import Theorems.RectangleTilingsStationaryUnaryRod
import Theorems.RectangleTilingsMachineEmitterWallMargins
import Theorems.RectangleTilingsActualScheduledParkingConnectors

/-! The parking hypotheses follow from the unchanged exposed machine
ports and the actual margins of their shared room. -/

set_option autoImplicit false
set_option maxHeartbeats 3900000
noncomputable section

namespace ContinuousRectangleTilings.ProjectedArray.LiteralMoviePorts

variable {M : ℕ+} {movie : Fin 4} {face : ℤ} {upper countBound : ℕ}
  {forward : Bool} {U : Finset (Site 4)}
  (T : LiteralMoviePorts M movie face upper countBound forward U)

theorem orientedParkingClip_short_lower (minWidth : ℕ)
    (hWidth : ∀ p j, j ≠ T.normal p → (minWidth : ℤ) ≤ (T.box p).upper j - (T.box p).lower j)
    (p : Fin T.count) (j : Fin 3) (hj : j ≠ (T.orientedParkingClip p).normal) :
    (minWidth : ℤ) ≤ (T.orientedParkingClip p).footprint.upper j - (T.orientedParkingClip p).footprint.lower j := by
  change (minWidth : ℤ) ≤ (T.box p).upper (movie.succAbove j) - (T.box p).lower (movie.succAbove j)
  apply hWidth
  intro h
  exact hj (Fin.succAbove_right_injective (h.trans (T.clipNormal_eq p).symm))

theorem orientedParkingClip_normal_lower (p : Fin T.count) :
    (M : ℤ) ≤ (T.orientedParkingClip p).footprint.upper (T.orientedParkingClip p).normal -
      (T.orientedParkingClip p).footprint.lower (T.orientedParkingClip p).normal := by
  have h := Int.ofNat_le.mpr (T.one_period_le_normalLength p)
  change (M : ℤ) ≤ ((T.asPeriodicMovieClip p).normalLength : ℤ) at h
  rw [PeriodicMovieClip.normalLength_cast] at h
  exact h

theorem stationaryUnaryRod_of_interior
    (A : HalfOpenLatticeBox 3) (minimum minWidth rawBound clearance : ℕ)
    (hMinimum : 0 < minimum) (hShortMinimum : minimum ≤ minWidth) (hPeriodMinimum : minimum ≤ (M : ℕ))
    (hBound : upper ≤ rawBound) (hClearance : 0 < clearance)
    (hWidth : ∀ p j, j ≠ T.normal p → (minWidth : ℤ) ≤ (T.box p).upper j - (T.box p).lower j)
    (hWalls : ∀ p j, A.lower j + (clearance : ℤ) ≤ (T.footprint p).lower j ∧
      (T.footprint p).upper j + (clearance : ℤ) ≤ A.upper j) (p : Fin T.count) :
    StationaryUnaryRod A (T.orientedParkingClip p) minimum rawBound clearance := by
  let X := T.orientedParkingClip p
  have hMargin (j : Fin 3) : A.lower j + (clearance : ℤ) ≤ X.footprint.lower j ∧
      X.footprint.upper j + (clearance : ℤ) ≤ A.upper j := hWalls p j
  have hW (j : Fin 3) : (minimum : ℤ) ≤ X.footprint.upper j - X.footprint.lower j := by
    by_cases h : j = X.normal
    · subst j
      exact (Int.ofNat_le.mpr hPeriodMinimum).trans (T.orientedParkingClip_normal_lower p)
    · exact (Int.ofNat_le.mpr hShortMinimum).trans (T.orientedParkingClip_short_lower minWidth hWidth p j h)
  have hCL : 0 < (clearance : ℤ) := Int.ofNat_lt.mpr hClearance
  have hNest : X.footprint.IsNestedIn A := by
    intro j
    obtain ⟨hLo, hHi⟩ := hMargin j
    have h := hW j
    exact ⟨by omega, by omega, by omega⟩
  have hLo := (hMargin X.normal).1
  have hHi := (hMargin X.normal).2
  have hNormalLo : (clearance : ℤ) ≤ X.footprint.lower X.normal - A.lower X.normal := by omega
  have hNormalHi : (clearance : ℤ) ≤ A.upper X.normal - X.footprint.upper X.normal := by omega
  have hNonspan : A.lower X.normal < X.footprint.lower X.normal := by omega
  exact ⟨hNest, hW,
    (fun j hj => (T.orientedParkingClip_transverse p j hj).2.trans (Int.ofNat_le.mpr hBound)),
    (fun j _ => hMargin j), ⟨Or.inr hNormalLo, Or.inr hNormalHi⟩, Or.inl hNonspan⟩

theorem orientedParkingClip_no_wall_contact
    (A : HalfOpenLatticeBox 3) (clearance : ℕ) (hClearance : 0 < clearance)
    (hWalls : ∀ p j, A.lower j + (clearance : ℤ) ≤ (T.footprint p).lower j ∧
      (T.footprint p).upper j + (clearance : ℤ) ≤ A.upper j)
    (p : Fin T.count) (j : Fin 3) :
    (T.orientedParkingClip p).footprint.lower j ≠ A.lower j ∧
      (T.orientedParkingClip p).footprint.upper j ≠ A.upper j := by
  have hPos : 0 < (clearance : ℤ) := Int.ofNat_lt.mpr hClearance
  obtain ⟨hl, hu⟩ : A.lower j + (clearance : ℤ) ≤ (T.orientedParkingClip p).footprint.lower j ∧
      (T.orientedParkingClip p).footprint.upper j + (clearance : ℤ) ≤ A.upper j := hWalls p j
  exact ⟨by omega, by omega⟩

end ContinuousRectangleTilings.ProjectedArray.LiteralMoviePorts
