import Theorems.RectangleTilingsNativeSlotFromPlanarFamily
import Theorems.RectangleTilingsWholeNativePhaseCapSpine

/-! Move the completed full physical wrapper back to the original axes. -/

set_option autoImplicit false
set_option maxHeartbeats 2500000
noncomputable section

namespace ContinuousRectangleTilings

open scoped Classical

theorem originalPhaseWrapper_of_reindexed {P : Finset (Box 3)} {κ : Type}
    (A : HalfOpenLatticeBox 3) (axis : Fin 3) (e : Fin 3 ≃ Fin 3) (hE : e 0 = axis)
    (lo hi : ℤ) (I : Finset κ) (F : κ → HalfOpenLatticeBox 3)
    (physical foreign : Finset (Site 3)) :
    let W := fun i => (F i).reindex e.symm
    let orig := phaseCapCells A axis lo hi ∪ I.biUnion (fun i => (W i).finsetCells)
    let norm := phaseCapCells (A.reindex e) 0 lo hi ∪ I.biUnion (fun i => (F i).finsetCells)
    (reindexRegion e physical ⊆ norm ↔ physical ⊆ orig) ∧
    (FiniteRegionTiling (reindexPalette e P) ((norm \ reindexRegion e physical) \ reindexRegion e foreign) ↔
      FiniteRegionTiling P ((orig \ physical) \ foreign)) := by
  intro W orig norm
  have hAxis : e.symm axis = 0 := by rw [← hE, Equiv.symm_apply_apply]
  have hW (i : κ) : reindexRegion e (W i).finsetCells = (F i).finsetCells := by
    rw [show (W i).finsetCells = reindexRegion e.symm (F i).finsetCells from
      HalfOpenLatticeBox.reindex_finsetCells (F i) e.symm]
    exact reindexRegion_symm_reindex e.symm (F i).finsetCells
  have hNorm : reindexRegion e orig = norm := by
    change reindexRegion e (phaseCapCells A axis lo hi ∪ I.biUnion (fun i => (W i).finsetCells)) = norm
    rw [reindexRegion_union, phaseCaps_reindex, hAxis, reindexRegion_biUnion]
    simp only [hW, norm]
  have hFull : reindexRegion e ((orig \ physical) \ foreign) =
      (norm \ reindexRegion e physical) \ reindexRegion e foreign := by
    rw [reindexRegion_sdiff e (orig \ physical) foreign, reindexRegion_sdiff e orig physical, hNorm]
  constructor
  · rw [← hNorm]
    change Finset.map _ physical ⊆ Finset.map _ orig ↔ physical ⊆ orig
    exact Finset.map_subset_map
  · constructor
    · intro h
      rw [← hFull] at h
      simpa only [reindexPalette_symm_reindex, reindexRegion_symm_reindex] using h.reindex e.symm
    · intro h
      exact hFull ▸ h.reindex e

end ContinuousRectangleTilings

