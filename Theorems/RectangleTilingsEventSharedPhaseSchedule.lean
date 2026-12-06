import Theorems.RectangleTilingsAuxiliaryBaseCompiler
import Theorems.RectangleTilingsEventNativeMeshes
import Theorems.RectangleTilingsConstructedOuterCap

/-! The original and auxiliary event constructions share one early phase and one late mesh. -/
set_option autoImplicit false
set_option maxHeartbeats 4800000
noncomputable section

namespace ContinuousRectangleTilings

open ProjectedArray

/-- Select the actual coprime auxiliary palette before its three-dimensional
threshold. After that threshold, enlarge its period, and choose a single
array scale congruent to one in both palettes. The native physical aperture
is fixed before any request for the regular chart mesh or wing. -/
theorem exists_eventSharedPhaseSchedule (M : ℕ+) (requiredWidth : ℕ) :
    ∃ c d : ℕ+, Nat.Coprime c d ∧ requiredWidth ≤ c ∧ requiredWidth ≤ d ∧
      (auxiliaryBarPalette M c d).card = 12 ∧
      ∀ auxiliaryThreshold : ℕ, ∃ period : ℕ+,
        auxiliaryThreshold ≤ (period : ℕ) ∧ (M : ℕ) ∣ (period : ℕ) ∧
        (∀ R ∈ auxiliaryBarPalette M c d, ∀ j,
          (R j : ℕ) ∣ (period : ℕ) ∧ (R j : ℕ) + requiredWidth + 1 ≤ (period : ℕ)) ∧
        ∀ scaleFloor : ℕ, ∃ a : ℕ,
          0 < a ∧ scaleFloor ≤ a ∧ Nat.ModEq (period : ℕ) a 1 ∧ Nat.ModEq (M : ℕ) a 1 ∧
          ∀ baseFat basePad baseOpening : ℕ, ∃ aperture pad T opening : ℕ,
            2 ≤ aperture ∧ baseFat ≤ aperture ∧ basePad ≤ pad ∧ aperture ≤ pad ∧ pad ≤ T ∧
            (period : ℕ) ∣ T ∧ (M : ℕ) ∣ T ∧ baseOpening ≤ opening ∧ 14 * T + 3 * pad ≤ opening ∧
            ∀ requested : ℕ, ∃ e : ℕ,
              requested ≤ wideNativeGridScale T e ∧ requested ≤ wideNativeGridWing T e ∧
              (period : ℕ) ∣ wideNativeGridScale T e ∧ (period : ℕ) ∣ wideNativeGridWing T e ∧
              (M : ℕ) ∣ wideNativeGridScale T e ∧ (M : ℕ) ∣ wideNativeGridWing T e := by
  obtain ⟨c, d, original, hCD, _, _, hC, hD, hCard, hOriginal, hSides⟩ :=
    exists_auxiliaryBarScales M requiredWidth
  refine ⟨c, d, hCD, hC, hD, hCard, ?_⟩
  intro auxiliaryThreshold
  let multiple := max 1 auxiliaryThreshold
  let period : ℕ+ := ⟨(original : ℕ) * multiple, Nat.mul_pos original.pos
    ((by decide : 0 < (1 : ℕ)).trans_le (le_max_left _ _))⟩
  have hDiv : (original : ℕ) ∣ (period : ℕ) := dvd_mul_right _ _
  have hLe : (original : ℕ) ≤ (period : ℕ) := Nat.le_of_dvd period.pos hDiv
  have hTh : auxiliaryThreshold ≤ (period : ℕ) := by
    change auxiliaryThreshold ≤ (original : ℕ) * multiple
    have hMul := Nat.mul_le_mul_right multiple (show 1 ≤ (original : ℕ) from original.pos)
    simp only [one_mul] at hMul
    exact (le_max_right 1 auxiliaryThreshold).trans hMul
  have hMP := hOriginal.trans hDiv
  refine ⟨period, hTh, hMP, fun R hR j => ⟨(hSides R hR j).1.trans hDiv, (hSides R hR j).2.trans hLe⟩, ?_⟩
  intro scaleFloor
  obtain ⟨a, ha, hPos, hPhase⟩ := exists_phaseOneScale_ge period scaleFloor
  exact ⟨a, hPos, ha,
    hPhase, hPhase.of_dvd hMP, fun p q r => exists_eventNativeMeshes M period hMP p q r⟩

end ContinuousRectangleTilings
