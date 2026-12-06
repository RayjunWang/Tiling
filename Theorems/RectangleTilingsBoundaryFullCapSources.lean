import Theorems.RectangleTilingsBoundaryCapSources
import Theorems.RectangleTilingsFullFaceCapRecoding

/-! Exact full-cap source readback after restoring each fixed receiver band. -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section

namespace ContinuousRectangleTilings

theorem boundaryFullCap_as_slab (host : HalfOpenLatticeBox 3) (axis : Fin 3)
    (reflected : Bool) (oldHeight buffer wing capHeight : ℕ) :
    boundaryFullCap host axis reflected oldHeight buffer wing capHeight =
      host.axisSlab axis
        (if reflected then host.upper axis else host.lower axis - ((oldHeight + buffer + capHeight : ℕ) : ℤ))
        (if reflected then host.upper axis + ((oldHeight + buffer + capHeight : ℕ) : ℤ) else host.lower axis) := by
  apply HalfOpenLatticeBox.ext <;> funext j
  all_goals
    by_cases hj : j = axis
    · subst j
      cases reflected <;> simp only [boundaryFullCap, boundaryReceiverCap, boundaryReceiverSeed,
        HalfOpenLatticeBox.axisSlab, Function.update_self, Bool.false_eq_true, if_false, if_true, Nat.cast_add] <;> omega
    · simp only [boundaryFullCap, HalfOpenLatticeBox.axisSlab, Function.update_of_ne hj]

def boundaryFullCaps {coarse : ℤ} {region : Finset (Site 3)} (A : ExteriorFatChart coarse region)
    (ambient : HalfOpenLatticeBox 3) (axis : Fin 3) (reflected : Bool)
    (oldHeight buffer wing capHeight : ℕ) : Finset (Site 3) :=
  (boundaryHostCells A ambient axis reflected).biUnion fun v =>
    (boundaryFullCap (A.cell v) axis reflected oldHeight buffer wing capHeight).finsetCells

theorem boundaryFullCaps_eq_capSources {coarse : ℤ} {region : Finset (Site 3)}
    (A : ExteriorFatChart coarse region) (ambient : HalfOpenLatticeBox 3)
    (axis : Fin 3) (reflected : Bool) (oldHeight buffer wing capHeight : ℕ) :
    boundaryFullCaps A ambient axis reflected oldHeight buffer wing capHeight =
      boundaryCapSources A ambient axis reflected
        (if reflected then ambient.upper axis else ambient.lower axis - ((oldHeight + buffer + capHeight : ℕ) : ℤ))
        (if reflected then ambient.upper axis + ((oldHeight + buffer + capHeight : ℕ) : ℤ) else ambient.lower axis) := by
  classical
  apply Finset.biUnion_congr rfl
  intro v hv
  rw [boundaryFullCap_as_slab]
  have hFace := (mem_boundaryHostCells A ambient axis reflected v).mp hv
  cases reflected <;> simp only [Bool.false_eq_true, if_false, if_true] at hFace ⊢ <;> rw [hFace]

theorem ExteriorFatChart.boundaryFullCaps_mem {coarse : ℤ} {region : Finset (Site 3)}
    (A : ExteriorFatChart coarse region) (hCoarse : 0 < coarse)
    (ambient : HalfOpenLatticeBox 3) (hInside : region ⊆ ambient.finsetCells)
    (axis : Fin 3) (reflected : Bool) (oldHeight buffer wing capHeight : ℕ) (u : Site 3) :
    u ∈ boundaryFullCaps A ambient axis reflected oldHeight buffer wing capHeight ↔
      (if reflected then ambient.upper axis else ambient.lower axis - ((oldHeight + buffer + capHeight : ℕ) : ℤ)) ≤ u axis ∧
      u axis < (if reflected then ambient.upper axis + ((oldHeight + buffer + capHeight : ℕ) : ℤ) else ambient.lower axis) ∧
      Function.update u axis (boundaryFaceSite ambient axis reflected) ∈ region := by
  rw [boundaryFullCaps_eq_capSources]
  exact A.boundaryCapSources_mem hCoarse ambient hInside axis reflected _ _ u

end ContinuousRectangleTilings
