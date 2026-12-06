import Theorems.RectangleTilingsTwoSidedCohortGrid
import Theorems.RectangleTilingsPhysicalTransverseComb

/-! Literal physical terminal arms of the two-sided comb. -/
set_option autoImplicit false
set_option maxHeartbeats 4500000
noncomputable section

namespace ContinuousRectangleTilings.TwoSidedCohortComb

open RectilinearNetworkSkeleton PrivateCohortComb

variable {n : ℕ} (W : TwoSidedCohortComb n)

def physicalWithEntrances (T : ℕ) (hT : 0 < T) (axis : Fin (n + 1) → Fin 3)
    (side : Fin (n + 1) → Bool) : ProtectedNetworkLayout (Room n) (Link n) (T : ℤ) :=
  (W.physical T hT).addEntranceArms (terminalEntrances axis side) (by
    rintro (j | j)
    · intro c hc
      have hc' : c = annularArmIndex (axis j) (side j) := Finset.mem_singleton.mp hc
      exact mem_annularRoomArms.mpr ⟨axis j, side j, hc'⟩
    · exact Finset.empty_subset _)

theorem physicalWithEntrances_arena (T : ℕ) (hT : 0 < T)
    (axis : Fin (n + 1) → Fin 3) (side : Fin (n + 1) → Bool) :
    (W.physicalWithEntrances T hT axis side).arena = (W.physical T hT).arena := rfl

theorem physicalWithEntrances_has_arm (T : ℕ) (hT : 0 < T) (axis : Fin (n + 1) → Fin 3)
    (side : Fin (n + 1) → Bool) (j : Fin (n + 1)) :
    annularArmIndex (axis j) (side j) ∈ (W.physicalWithEntrances T hT axis side).arms (terminal j) :=
  Finset.mem_union_right _ (Finset.mem_singleton_self _)

/-- Open the actual incoming arms before returning from the routing
coordinate order to the original physical order. -/
def physicalTransverse (T : ℕ) (hT : 0 < T) (e : Fin 3 ≃ Fin 3)
    (side : Fin (n + 1) → Bool) : ProtectedNetworkLayout (Room n) (Link n) (T : ℤ) :=
  (W.physicalWithEntrances T hT (fun _ => e.symm 2) side).reindex e.symm

/-- The terminal room and core retain precisely the chosen physical
grid placement. Its own outside lead meets the actual open arm and
stays disjoint from the entire late comb. -/
theorem physicalTransverse_leadGeometry (T : ℕ) (hT : 0 < T) (e : Fin 3 ≃ Fin 3)
    (side : Fin (n + 1) → Bool) (p : Fin (n + 1)) (R : HalfOpenLatticeBox 3) (q : Site 3)
    (hSite : W.roomSite (terminal p) = reindexSite e q)
    (hApart : Disjoint (W.physical T hT).arena ((nativeWideLeadTube R T q (side p) false).reindex e).finsetCells) :
    let L := W.physicalTransverse T hT e side
    let outer := nativeWideLeadTube R T q (side p) false
    let core := nativeWideLeadTube R T q (side p) true
    L.room (terminal p) = placedGridRoom T q ∧ L.roomCore (terminal p) = placedGridCore T q ∧
      annularArmIndex 2 (side p) ∈ L.arms (terminal p) ∧
      CorridorRoomProfile outer core (L.room (terminal p)) (L.roomCore (terminal p)) 2 (side p) ∧
      Disjoint L.arena outer.finsetCells := by
  intro L outer core
  have hRoom : L.room (terminal p) = placedGridRoom T q := by
    change (placedGridRoom T (W.roomSite (terminal p))).reindex e.symm = _
    rw [hSite]
    apply HalfOpenLatticeBox.ext <;> funext j <;>
      simp only [HalfOpenLatticeBox.reindex, reindexSite_apply, placedGridRoom, e.apply_symm_apply]
  have hCore : L.roomCore (terminal p) = placedGridCore T q := by
    change (placedGridCore T (W.roomSite (terminal p))).reindex e.symm = _
    rw [hSite]
    apply HalfOpenLatticeBox.ext <;> funext j <;>
      simp only [HalfOpenLatticeBox.reindex, reindexSite_apply, placedGridCore, e.apply_symm_apply]
  have hArm : annularArmIndex 2 (side p) ∈ L.arms (terminal p) := by
    have h := (W.physicalWithEntrances T hT (fun _ => e.symm 2) side).reindex_arm e.symm
      (W.physicalWithEntrances_has_arm T hT (fun _ => e.symm 2) side p)
    simpa only [Equiv.symm_symm, e.apply_symm_apply] using h
  have hProfile : CorridorRoomProfile outer core (L.room (terminal p)) (L.roomCore (terminal p)) 2 (side p) := by
    rw [hRoom, hCore]
    exact nativeWideLead_roomProfile R T q (side p)
  have hDis : Disjoint L.arena outer.finsetCells := by
    rw [show L.arena = reindexRegion e.symm (W.physical T hT).arena by
      unfold L physicalTransverse
      rw [ProtectedNetworkLayout.reindex_arena, W.physicalWithEntrances_arena]]
    have h := disjoint_reindexRegion e.symm hApart
    rwa [HalfOpenLatticeBox.reindex_finsetCells, reindexRegion_symm_reindex] at h
  exact ⟨hRoom, hCore, hArm, hProfile, hDis⟩

theorem physicalTransverse_connected (T : ℕ) (hT : 0 < T) (e : Fin 3 ≃ Fin 3)
    (side : Fin (n + 1) → Bool) :
    ∀ v, Relation.ReflTransGen (W.physicalTransverse T hT e side).roomAdjacent (spine 0) v :=
  W.physical_connected T hT


end ContinuousRectangleTilings.TwoSidedCohortComb

