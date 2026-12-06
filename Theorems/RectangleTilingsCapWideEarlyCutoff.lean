import Theorems.RectangleTilingsFlexibleLateCapCollar
import Theorems.RectangleTilingsTwoPeriodicCapAnnulus

/-! Choose both collar thresholds before physical time and dimensions. -/
set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

def capWideEarlyCutoff {P : Finset (Box 4)} (hP : TwoAxisCondition P) (M : ℕ+)
    (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)) {C : ℕ}
    (hC : 0 < C) (emit : PrimitiveCapOutletEmitter P M C) : ℕ :=
  max (StationaryColumnCollar.exists_flexibleLateCapCollar_four hP M hM hC emit).choose
    (hP.exists_positive_twoPeriodicCapAnnulus_four M hM).choose

end ContinuousRectangleTilings
