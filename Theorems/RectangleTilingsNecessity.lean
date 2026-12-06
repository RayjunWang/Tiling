import Theorems.RectangleTilingsPlanarObstruction
import Theorems.RectangleTilingsReduction

set_option autoImplicit false

namespace ContinuousRectangleTilings

/-- The two-axis arithmetic condition is necessary in every dimension. -/
theorem HasContinuousTiling.twoAxisCondition {d : ℕ} {P : Finset (Box d)}
    (h : HasContinuousTiling P) : TwoAxisCondition P :=
  h.twoAxisCondition_of_planarBarObstruction BarCocycle.noContinuousPlanarBars

/-- Both arithmetic conditions are necessary, without a dimension bound. -/
theorem HasContinuousTiling.arithmetic_conditions {d : ℕ} {P : Finset (Box d)}
    (h : HasContinuousTiling P) : VolumeGCDOne P ∧ TwoAxisCondition P :=
  ⟨h.volumeGCDOne, h.twoAxisCondition⟩

/-- Only four-dimensional sufficiency is needed to complete the classification
in dimensions one to four. -/
theorem classification_of_four_dimensional_sufficiency
    (hfour : ∀ Q : Finset (Box 4),
      Q.Nonempty → VolumeGCDOne Q → TwoAxisCondition Q → HasContinuousTiling Q)
    (d : ℕ) (hd_min : 1 ≤ d) (hd_max : d ≤ 4)
    (P : Finset (Box d)) (hP : P.Nonempty) :
    HasContinuousTiling P ↔ VolumeGCDOne P ∧ TwoAxisCondition P :=
  classification_of_planarBarObstruction_and_four BarCocycle.noContinuousPlanarBars
    hfour d hd_min hd_max P hP

end ContinuousRectangleTilings
