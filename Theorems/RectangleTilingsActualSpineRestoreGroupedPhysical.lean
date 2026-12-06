import Theorems.RectangleTilingsUniformProjectedPhaseSpine

/-! The grouped held rooms are used for geometric selection. Their
already positive interiors restore the original literal physical holes. -/

set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section

namespace ContinuousRectangleTilings

open scoped Classical

theorem grouped_physical_complement_charge_zero {d : ℕ} {P : Finset (Box d)}
    {ambient physical grouped : Finset (Site d)}
    (hSub : physical ⊆ grouped) (hAmbient : grouped ⊆ ambient)
    (hZero : finiteRegionCharge P (ambient \ physical) = 0)
    (hPatch : FiniteRegionTiling P (grouped \ physical)) :
    finiteRegionCharge P (ambient \ grouped) = 0 := by
  rw [finiteRegionCharge_sdiff_of_subset _ _ _ hAmbient, sub_eq_zero]
  rw [finiteRegionCharge_sdiff_of_subset _ _ _ (hSub.trans hAmbient), sub_eq_zero] at hZero
  have hp := hPatch.charge_eq_zero
  rw [finiteRegionCharge_sdiff_of_subset _ _ _ hSub, sub_eq_zero] at hp
  exact hZero.trans hp.symm

def ActualPositivePhaseSpine.restore_physical
    {ι : Type} {P : Finset (Box 3)} {A : HalfOpenLatticeBox 3} {lo hi : ℤ} {M fine : ℕ} {grid : Site 3}
    {physical grouped outside : Finset (Site 3)}
    {J : Finset ι} {foreign : ι → HalfOpenLatticeBox 3} {count earlyGap : ℕ}
    (H : ActualPositivePhaseSpine P A lo hi M fine grid grouped outside J foreign count earlyGap)
    (hSub : physical ⊆ grouped) (hAway : Disjoint outside grouped)
    (hPatch : FiniteRegionTiling P (grouped \ physical)) :
    ActualPositivePhaseSpine P A lo hi M fine grid physical outside J foreign count earlyGap := by
  letI : Fintype H.key := H.finite
  exact ⟨H.key, H.finite, H.W, H.card, H.positive.restore_physical hSub hAway hPatch, H.clearance⟩

end ContinuousRectangleTilings

