import Theorems.RectangleTilingsReindexNativeLead
import Theorems.RectangleTilingsReindexRegularCharts

/-! Put a regular transverse comb and its literal leads back in physical axes. -/
set_option autoImplicit false
set_option maxHeartbeats 2400000
noncomputable section

namespace ContinuousRectangleTilings

/-- The entrance label transports with the axis and keeps its orientation. -/
theorem reindex_annularArmIndex (e : Fin 3 ≃ Fin 3) (i : Fin 3) (side : Bool) :
    (fun j => annularArmIndex i side (e j)) = annularArmIndex (e.symm i) side := by
  funext j
  by_cases h : j = e.symm i
  · subst j
    rw [e.apply_symm_apply]
    simp [annularArmIndex]
  · have he : e j ≠ i := fun h' => h (e.injective (h'.trans (e.apply_symm_apply i).symm))
    simp [annularArmIndex, Function.update_of_ne h, Function.update_of_ne he]

private theorem annularGridCell_reindex_full (e : Fin 3 ≃ Fin 3) (A B : HalfOpenLatticeBox 3)
    (a : AnnularRoomIndex) :
    (annularGridCell A B a).reindex e = annularGridCell (A.reindex e) (B.reindex e) (fun j => a (e j)) := by
  apply HalfOpenLatticeBox.ext <;> funext j <;> cases h : a (e j) with
  | none => exact rfl
  | some s => cases s <;> rfl

namespace ProtectedNetworkLayout

variable {V E : Type} {g : ℤ} (L : ProtectedNetworkLayout V E g) (e : Fin 3 ≃ Fin 3)

/-- Relabel the coordinates of the full layout, including all
physical cut profiles, open arms and disjointness certificates. -/
def reindex : ProtectedNetworkLayout V E g where
  room v := (L.room v).reindex e
  roomCore v := (L.roomCore v).reindex e
  arms v := (L.arms v).image (fun a j => a (e j))
  corridor t := (L.corridor t).reindex e
  corridorCore t := (L.corridorCore t).reindex e
  axis t := e.symm (L.axis t)
  left := L.left
  right := L.right
  roomMargins v j c := by
    have h := L.roomMargins v (e j) c
    cases c with
    | none => exact h
    | some s => cases s <;> exact h
  arms_valid v a ha := by
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨j, side, rfl⟩ := mem_annularRoomArms.mp (L.arms_valid v hb)
    rw [reindex_annularArmIndex]
    exact mem_annularRoomArms.mpr ⟨e.symm j, side, rfl⟩
  corridorShell t := (L.corridorShell t).reindex e
  leftProfile t := (L.leftProfile t).reindex e
  rightProfile t := (L.rightProfile t).reindex e
  left_arm t := Finset.mem_image.mpr ⟨_, L.left_arm t, reindex_annularArmIndex _ _ _⟩
  right_arm t := Finset.mem_image.mpr ⟨_, L.right_arm t, reindex_annularArmIndex _ _ _⟩
  outer_disjoint u v hne := by
    dsimp only
    have h : ∀ i : V ⊕ E,
        Sum.elim (fun k => (L.room k).reindex e) (fun k => (L.corridor k).reindex e) i = (L.outerBox i).reindex e := by
      rintro (i | i) <;> rfl
    rw [h u, h v, HalfOpenLatticeBox.reindex_finsetCells, HalfOpenLatticeBox.reindex_finsetCells]
    exact disjoint_reindexRegion e (L.outer_disjoint hne)

theorem reindex_arena [Fintype V] [Fintype E] :
    (L.reindex e).arena = reindexRegion e L.arena := by
  unfold arena
  rw [reindexRegion_biUnion]
  apply Finset.biUnion_congr rfl
  rintro (v | t) _ <;> exact HalfOpenLatticeBox.reindex_finsetCells _ _

theorem reindex_innerNetwork [Fintype V] [Fintype E] :
    (L.reindex e).innerNetwork = reindexRegion e L.innerNetwork := by
  classical
  unfold innerNetwork
  rw [reindexRegion_biUnion]
  apply Finset.biUnion_congr rfl
  rintro (v | t) _
  · change roomInnerNetwork ((L.room v).reindex e) ((L.roomCore v).reindex e)
      ((L.arms v).image fun a j => a (e j)) = reindexRegion e (roomInnerNetwork (L.room v) (L.roomCore v) (L.arms v))
    unfold roomInnerNetwork
    rw [reindexRegion_union, ← HalfOpenLatticeBox.reindex_finsetCells, reindexRegion_biUnion]
    congr 1
    ext x
    simp only [Finset.mem_biUnion, Finset.mem_image]
    constructor
    · rintro ⟨a, ⟨b, hb, rfl⟩, hx⟩
      rw [← annularGridCell_reindex_full, HalfOpenLatticeBox.reindex_finsetCells] at hx
      exact ⟨b, hb, hx⟩
    · rintro ⟨a, ha, hx⟩
      refine ⟨_, ⟨a, ha, rfl⟩, ?_⟩
      rw [← annularGridCell_reindex_full, HalfOpenLatticeBox.reindex_finsetCells]
      exact hx
  · exact HalfOpenLatticeBox.reindex_finsetCells _ _

theorem reindex_arm {v : V} {i : Fin 3} {side : Bool}
    (h : annularArmIndex i side ∈ L.arms v) :
    annularArmIndex (e.symm i) side ∈ (L.reindex e).arms v :=
  Finset.mem_image.mpr ⟨_, h, reindex_annularArmIndex _ _ _⟩

theorem reindex_roomAdjacent {v w : V} : (L.reindex e).roomAdjacent v w ↔ L.roomAdjacent v w := Iff.rfl

end ProtectedNetworkLayout

end ContinuousRectangleTilings
