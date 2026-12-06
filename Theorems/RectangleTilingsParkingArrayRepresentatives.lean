import Theorems.RectangleTilingsBackwardEventUnaryParkingJoin
import Theorems.RectangleTilingsPrefixArrayStages
import Theorems.RectangleTilingsUnaryParkingArrayStage

/-! Match the actual held array to either orientation of a parking
collar. The carrier keys and footprints stay literal, even when the
chronological stage uses reduced height representatives. -/

set_option autoImplicit false
set_option maxHeartbeats 3700000
noncomputable section

namespace ContinuousRectangleTilings.ProjectedArray.ArrayBoundary

variable {P : Finset (Box 4)} {movie : Fin 4} {scale : ℕ}

theorem exists_parkingRepresentative
    (A : ArrayBoundary P movie scale) (M : ℕ+) (forward : Bool)
    (base : Finset (Site 3)) (height : ℕ) (hHeight : (M : ℕ) ≤ height) (hPeriod : (M : ℕ) ∣ height)
    (hInside : ∀ p ∈ A.carriers, (arrayFootprint movie (A.atom p) scale).finsetCells ⊆ base) :
    ∃ B : ArrayBoundary P movie scale,
      B.carriers = A.carriers ∧ B.footprintSupport = A.footprintSupport ∧ B.Fits base height ∧
      if forward then A.PhaseMatched M B else (B.reflectHeight height).PhaseMatched M A := by
  let periodic := A.periodicRepresentative M
  have hCanonical (p : ArrayCarrier P) : periodic.height p ≤ (M : ℕ) :=
    (Nat.mod_lt _ M.pos).le
  have hFit : periodic.Fits base height :=
    fun p hp => ⟨(hCanonical p).trans hHeight, hInside p hp⟩
  cases forward
  · let B := periodic.reflectHeight (M : ℕ)
    refine ⟨B, rfl, rfl, fun p hp => ⟨(Nat.sub_le _ _).trans hHeight, hInside p hp⟩, ?_⟩
    change (B.reflectHeight height).PhaseMatched M A
    refine ⟨rfl, fun p hp => ?_⟩
    have hRewrite : height - ((M : ℕ) - periodic.height p) =
        height - (M : ℕ) + periodic.height p := by
      have hp := hCanonical p
      omega
    have hMod : Nat.ModEq (M : ℕ) (height - (M : ℕ)) 0 :=
      Nat.modEq_zero_iff_dvd.mpr (Nat.dvd_sub hPeriod (dvd_refl _))
    change Nat.ModEq (M : ℕ) (height - ((M : ℕ) - periodic.height p)) (A.height p)
    rw [hRewrite]
    simpa only [zero_add] using hMod.add ((A.periodicRepresentative_phase M).2 p hp).symm
  · exact ⟨periodic, rfl, rfl, hFit, A.periodicRepresentative_phase M⟩

end ContinuousRectangleTilings.ProjectedArray.ArrayBoundary
