import Theorems.RectangleTilingsNativePhaseSliceReadback
import Theorems.RectangleTilingsProjectedChargeLift
import Theorems.RectangleTilingsReindexFiniteTiling
import Theorems.RectangleTilingsLiteralGroupedPhaseSolver

/-! The three normal-first projected palettes of one four-dimensional
movie share every original side period and the two-axis condition. -/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

def phaseNativeCoordinates (movie : Fin 4) (axis : Fin 3) : Fin 3 ≃ Fin 3 :=
  phaseNativeFirstEquiv axis (phaseLateralEquiv movie axis (phaseMovieFirstEquiv movie axis)
    (phaseMovieFirstEquiv_spec movie axis))

@[simp] theorem phaseNativeCoordinates_zero (movie : Fin 4) (axis : Fin 3) :
    phaseNativeCoordinates movie axis 0 = axis := rfl

def phaseNativePalette (P : Finset (Box 4)) (movie : Fin 4) (axis : Fin 3) : Finset (Box 3) :=
  reindexPalette (phaseNativeCoordinates movie axis) (deleteAxisPalette P movie)

theorem TwoAxisCondition.phaseNativePalette {P : Finset (Box 4)} (hP : TwoAxisCondition P)
    (movie : Fin 4) (axis : Fin 3) : TwoAxisCondition (phaseNativePalette P movie axis) :=
  (hP.deleteAxisPalette movie).reindexPalette (phaseNativeCoordinates movie axis)

theorem phaseNativePalette_period {P : Finset (Box 4)} (movie : Fin 4) (axis : Fin 3) (M : ℕ)
    (hM : ∀ T ∈ P, ∀ j, (T j : ℕ) ∣ M) :
    ∀ T ∈ phaseNativePalette P movie axis, ∀ j, (T j : ℕ) ∣ M := by
  intro T hT j
  obtain ⟨S, hS, rfl⟩ := Finset.mem_map.mp hT
  obtain ⟨U, hU, rfl⟩ := Finset.mem_image.mp hS
  exact hM U hU (movie.succAbove (phaseNativeCoordinates movie axis j))

theorem exists_commonPositiveFinThreeThreshold (n : Fin 3 → ℕ) (h : ∀ i, 0 < n i) :
    ∃ N : ℕ, 0 < N ∧ ∀ i, n i ≤ N := by
  have hBound (i : Fin 3) : n i ≤ Finset.univ.sup n := Finset.le_sup (Finset.mem_univ i)
  exact ⟨Finset.univ.sup n, (h 0).trans_le (hBound 0), hBound⟩

end ContinuousRectangleTilings
