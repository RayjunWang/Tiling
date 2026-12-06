import Theorems.RectangleTilingsNativeFreeWindow
import Theorems.RectangleTilingsExteriorReceiverWindow

/-! Literal receiver-cell bounds from one actual endpoint-grid neighbor. -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section

namespace ContinuousRectangleTilings

theorem ExteriorFatChart.enclosure_face_grid_neighbor_bounded {fat : ℤ} {region : Finset (Site 3)}
    (A : ExteriorFatChart fat region) (levels : Fin 3 → Finset ℤ)
    (hGrid : ∀ v, (A.cell v).IsGridCell levels)
    (window : HalfOpenLatticeBox 3) (axis : Fin 3) (reflected : Bool)
    (hEndpoints : ∀ j, window.lower j ∈ levels j ∧ window.upper j ∈ levels j)
    (hPos : ∀ j, window.lower j < window.upper j)
    (hSite : enclosureFaceNeighborSite window axis reflected ∈ region) :
    ∃ v, (if reflected then window.lower axis = (A.cell v).upper axis
      else window.upper axis = (A.cell v).lower axis) ∧
      ∀ j ≠ axis, (A.cell v).lower j = window.lower j ∧ (A.cell v).upper j ≤ window.upper j := by
  classical
  rw [← A.cover] at hSite
  obtain ⟨v, _, hv⟩ := Finset.mem_biUnion.mp hSite
  have hu := ((A.cell v).mem_finsetCells_iff _).mp hv
  refine ⟨v, ?_, ?_⟩
  · cases reflected
    · have hh := hu axis
      simp only [enclosureFaceNeighborSite, Function.update_self, Bool.false_eq_true, if_false] at hh
      have hl := (hGrid v).level_outside (hEndpoints axis).2
      simp only [Bool.false_eq_true, if_false]
      omega
    · have hh := hu axis
      simp only [enclosureFaceNeighborSite, Function.update_self, if_true] at hh
      have hl := (hGrid v).level_outside (hEndpoints axis).1
      simp only [if_true]
      omega
  · intro j hj
    have hh := hu j
    simp only [enclosureFaceNeighborSite, Function.update_of_ne hj] at hh
    have hl := (hGrid v).level_outside (hEndpoints j).1
    have hu := (hGrid v).level_outside (hEndpoints j).2
    have hp := hPos j
    exact ⟨by omega, by omega⟩

theorem ExteriorReceiver.normal_fits_in_far_neighbor {P : Finset (Box 3)} {M a K gap : ℕ}
    {R : HalfOpenLatticeBox 3} (X : ExteriorReceiver P M a K gap R) (neighbor : HalfOpenLatticeBox 3)
    (hShared : if X.reflected then neighbor.upper X.axis = R.lower X.axis
      else neighbor.lower X.axis = R.upper X.axis)
    (hDepth : (X.height : ℤ) ≤ neighbor.upper X.axis - neighbor.lower X.axis) :
    neighbor.lower X.axis ≤ X.receivingBox.lower X.axis ∧
      X.receivingBox.upper X.axis ≤ neighbor.upper X.axis := by
  have hl := R.farLayerBox_normal_lower X.axis X.reflected X.height
  have hu := R.farLayerBox_normal_upper X.axis X.reflected X.height
  change X.receivingBox.lower X.axis = _ at hl
  change X.receivingBox.upper X.axis = _ at hu
  by_cases h : X.reflected = true
  · simp only [if_pos h] at hl hu hShared
    exact ⟨by omega, by omega⟩
  · simp only [if_neg h] at hl hu hShared
    exact ⟨by omega, by omega⟩

end ContinuousRectangleTilings
