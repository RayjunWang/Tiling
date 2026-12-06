import Theorems.RectangleTilingsActualWideCapClosure
import Theorems.RectangleTilingsActualOutwardAttachedReadback
import Theorems.RectangleTilingsPreparedAttachedCapRoster

/-! Select the positive attached cap in the same right-hand index used
by the actual backward chronology, then close four-dimensional sufficiency. -/

set_option autoImplicit false
set_option maxHeartbeats 10000000
noncomputable section

namespace ContinuousRectangleTilings

open ProjectedArray ActualDirectionalMoviePlan

theorem TwoAxisCondition.hasContinuousTiling_four
    {P : Finset (Box 4)} (hP : TwoAxisCondition P) (hV : VolumeGCDOne P) :
    HasContinuousTiling P := by
  apply hP.hasContinuousTiling_four_of_wideCapEmission hV
  intro M _ U solver hCut _ K B0 _ L ι inst A I B kind top S W clearance size V
  intro T _ _ _ _ _ _
  obtain ⟨F⟩ := V.exists_positiveAttachedOutwardCap T (Prepared.firstAttachedIndex K)
  exact Prepared.PositiveOutwardCap.toAttachedWideEmission V F hCut

end ContinuousRectangleTilings
