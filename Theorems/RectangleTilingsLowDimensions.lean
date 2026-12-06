import Theorems.RectangleTilingsAssembly
import Theorems.RectangleTilingsNecessity
import Theorems.RectangleTilingsTwoAxisBands

/-!
# Sufficiency in dimensions one and two

In these dimensions the band fillers cover every sufficiently large
unpunctured box. Applying the coarse partition gives the continuous tiling.
-/

set_option autoImplicit false

namespace ContinuousRectangleTilings

theorem VolumeGCDOne.hasContinuousTiling_one {P : Finset (Box 1)} (hV : VolumeGCDOne P) :
    HasContinuousTiling P := by
  obtain ⟨cutoff, hfill⟩ := hV.exists_axisBandTiling_threshold
  apply hasContinuousTiling_of_eventual_box_fillings cutoff
  intro B hB
  exact hfill B 0 (hB 0) (fun j h => (h (Fin.eq_zero j)).elim)
    (fun _ j h => (h (Fin.eq_zero j)).elim)

theorem TwoAxisCondition.hasContinuousTiling_two {P : Finset (Box 2)} (hP : TwoAxisCondition P) :
    HasContinuousTiling P := by
  obtain ⟨cutoff, hfill⟩ := hP.exists_twoAxisBandTiling_threshold
    (i := (0 : Fin 2)) (j := 1) (by decide)
  apply hasContinuousTiling_of_eventual_box_fillings cutoff
  intro B hB
  have hordered (i : Fin 2) : B.lower i ≤ B.upper i := by
    have h := (Int.natCast_nonneg cutoff).trans (hB i)
    exact sub_nonneg.mp h
  refine hfill B (hB 0) (hB 1) hordered (fun _ _ k h0 h1 => ?_)
  fin_cases k <;> contradiction

/-- The full classification, with both directions, in dimensions one and two. -/
theorem classification_of_le_two (d : ℕ) (hd_min : 1 ≤ d) (hd_max : d ≤ 2)
    (palette : Finset (Box d)) :
    HasContinuousTiling palette ↔ VolumeGCDOne palette ∧ TwoAxisCondition palette := by
  refine ⟨HasContinuousTiling.arithmetic_conditions, ?_⟩
  have hd : d = 1 ∨ d = 2 := by omega
  rcases hd with rfl | rfl
  · exact fun h => h.1.hasContinuousTiling_one
  · exact fun h => h.2.hasContinuousTiling_two

end ContinuousRectangleTilings

