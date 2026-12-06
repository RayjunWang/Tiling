import Theorems.RectangleTilingsActualTwoSidedCohortComb
import Theorems.RectangleTilingsTwoSidedPhysicalTransverse
import Theorems.RectangleTilingsCohortLayoutFamily
import Theorems.RectangleTilingsCoarseCombCutReadback

/-! The actual native and array rooms are preserved in the common cohort layout. -/
set_option autoImplicit false
set_option maxHeartbeats 6000000
noncomputable section

namespace ContinuousRectangleTilings.LiteralCohortTags

open PrivateCohortComb RectilinearNetworkSkeleton

variable {ι : Type} (S : Finset ι) (level : ι → ℤ) (len : ι → ℕ) (start top : ℤ)

def slotCohortCut (t : Slot S level len start top) : Cut S level len start top :=
  ⟨height level len t.val, Finset.mem_image.mpr ⟨t.val, t.property, rfl⟩⟩

abbrev CohortSize (z : Cut S level len start top) := (groups S level len start top z).card

abbrev CohortRooms := Σ z : Cut S level len start top, Room (CohortSize S level len start top z)
abbrev CohortLinks := Σ z : Cut S level len start top, Link (CohortSize S level len start top z)

variable (W : ∀ z, TwoSidedCohortComb (CohortSize S level len start top z))
  (order : ∀ z, Fin (CohortSize S level len start top z + 1) ≃
    ↥(cohortCombMembers S level len start top z))
  (side : Slot S level len start top → Bool)

def cohortNativeIndex (t : Slot S level len start top) :
    Fin (CohortSize S level len start top (slotCohortCut S level len start top t) + 1) :=
  (order _).symm ⟨.inl t, (inl_mem_cohortCombMembers S level len start top).mpr rfl⟩

def cohortOutputIndex (z : Cut S level len start top) :
    Fin (CohortSize S level len start top z + 1) :=
  (order z).symm ⟨.inr z, (inr_mem_cohortCombMembers S level len start top).mpr rfl⟩

def cohortNativeRoom (t : Slot S level len start top) : CohortRooms S level len start top :=
  ⟨slotCohortCut S level len start top t, terminal (cohortNativeIndex S level len start top order t)⟩

def cohortOutputRoom (z : Cut S level len start top) : CohortRooms S level len start top :=
  ⟨z, terminal (cohortOutputIndex S level len start top order z)⟩

def twoSidedCohortLayout (T : ℕ) (hT : 0 < T) (z : Cut S level len start top) :
    ProtectedNetworkLayout (Room (CohortSize S level len start top z))
      (Link (CohortSize S level len start top z)) (T : ℤ) :=
  (W z).physicalTransverse T hT cohortRoutingAxes (fun j => (order z j).val.elim side (fun _ => false))

theorem twoSidedCohortLayout_arena (T : ℕ) (hT : 0 < T) (z : Cut S level len start top) :
    (twoSidedCohortLayout S level len start top W order side T hT z).arena =
      reindexRegion cohortRoutingAxes.symm ((W z).physical T hT).arena := by
  unfold twoSidedCohortLayout TwoSidedCohortComb.physicalTransverse
  rw [ProtectedNetworkLayout.reindex_arena, TwoSidedCohortComb.physicalWithEntrances_arena]

theorem twoSidedCohortLayout_connected (T : ℕ) (hT : 0 < T) (z : Cut S level len start top)
    (v : Room (CohortSize S level len start top z)) :
    Relation.ReflTransGen (twoSidedCohortLayout S level len start top W order side T hT z).roomAdjacent
        (spine 0) v :=
  (W z).physicalTransverse_connected T hT cohortRoutingAxes _ v

theorem twoSidedCohortLayout_pairwise (T : ℕ) (hT : 0 < T)
    (hDisjoint : Pairwise fun z u => Disjoint ((W z).physical T hT).arena ((W u).physical T hT).arena) :
    Pairwise fun z u => Disjoint (twoSidedCohortLayout S level len start top W order side T hT z).arena
      (twoSidedCohortLayout S level len start top W order side T hT u).arena := by
  intro z u h
  rw [twoSidedCohortLayout_arena, twoSidedCohortLayout_arena]
  exact disjoint_reindexRegion cohortRoutingAxes.symm (hDisjoint h)

def commonTwoSidedCohortLayout (T : ℕ) (hT : 0 < T)
    (hDisjoint : Pairwise fun z u => Disjoint ((W z).physical T hT).arena ((W u).physical T hT).arena) :
    ProtectedNetworkLayout (CohortRooms S level len start top) (CohortLinks S level len start top) (T : ℤ) :=
  ProtectedNetworkLayout.sigmaFamily (twoSidedCohortLayout S level len start top W order side T hT)
    (twoSidedCohortLayout_pairwise S level len start top W order side T hT hDisjoint)

variable {S level len start top W order side}
  {q : Slot S level len start top → Site 3} {array : Cut S level len start top → Site 3}
  (hRead : ∀ z j, (W z).roomSite (terminal j) =
    reindexSite cohortRoutingAxes ((order z j).val.elim q array))

include hRead

private theorem cohortPlacedRoom_eq (T : ℕ) (hT : 0 < T) (z : Cut S level len start top)
    (j : Fin (CohortSize S level len start top z + 1)) :
    let L := twoSidedCohortLayout S level len start top W order side T hT z
    L.room (terminal j) = placedGridRoom T ((order z j).val.elim q array) ∧
      L.roomCore (terminal j) = placedGridCore T ((order z j).val.elim q array) := by
  intro L
  constructor
  · change (placedGridRoom T ((W z).roomSite (terminal j))).reindex cohortRoutingAxes.symm = _
    rw [hRead]
    apply HalfOpenLatticeBox.ext <;> funext k <;>
      simp [HalfOpenLatticeBox.reindex, reindexSite_apply, placedGridRoom]
  · change (placedGridCore T ((W z).roomSite (terminal j))).reindex cohortRoutingAxes.symm = _
    rw [hRead]
    apply HalfOpenLatticeBox.ext <;> funext k <;>
      simp [HalfOpenLatticeBox.reindex, reindexSite_apply, placedGridCore]

theorem commonTwoSidedCohortLayout_nativeRoom (T : ℕ) (hT : 0 < T)
    (hDisjoint : Pairwise fun z u => Disjoint ((W z).physical T hT).arena ((W u).physical T hT).arena)
    (t : Slot S level len start top) :
    let L := commonTwoSidedCohortLayout S level len start top W order side T hT hDisjoint
    let v := cohortNativeRoom S level len start top order t
    L.room v = placedGridRoom T (q t) ∧ L.roomCore v = placedGridCore T (q t) ∧
      annularArmIndex 2 (side t) ∈ L.arms v := by
  intro L v
  let z := slotCohortCut S level len start top t
  let j := cohortNativeIndex S level len start top order t
  have hTag : (order z j).val = .inl t := by
    unfold j cohortNativeIndex
    rw [Equiv.apply_symm_apply]
  have hRoom := cohortPlacedRoom_eq (side := side) hRead T hT z j
  rw [hTag] at hRoom
  refine ⟨hRoom.1, hRoom.2, ?_⟩
  let ss (k : Fin (CohortSize S level len start top z + 1)) := (order z k).val.elim side (fun _ => false)
  have hArm := ((W z).physicalWithEntrances T hT (fun _ => cohortRoutingAxes.symm 2) ss).reindex_arm
    cohortRoutingAxes.symm ((W z).physicalWithEntrances_has_arm T hT (fun _ => cohortRoutingAxes.symm 2) ss j)
  have hSide : ss j = side t := by simp [ss, hTag]
  change annularArmIndex 2 (side t) ∈ ((W z).physicalTransverse T hT cohortRoutingAxes ss).arms (terminal j)
  simpa only [Equiv.symm_symm, Equiv.apply_symm_apply, hSide, TwoSidedCohortComb.physicalTransverse] using hArm

theorem commonTwoSidedCohortLayout_outputRoom (T : ℕ) (hT : 0 < T)
    (hDisjoint : Pairwise fun z u => Disjoint ((W z).physical T hT).arena ((W u).physical T hT).arena)
    (z : Cut S level len start top) :
    let L := commonTwoSidedCohortLayout S level len start top W order side T hT hDisjoint
    let v := cohortOutputRoom S level len start top order z
    L.room v = placedGridRoom T (array z) ∧ L.roomCore v = placedGridCore T (array z) := by
  intro L v
  let j := cohortOutputIndex S level len start top order z
  have hTag : (order z j).val = .inr z := by
    unfold j cohortOutputIndex
    rw [Equiv.apply_symm_apply]
  have hRoom := cohortPlacedRoom_eq (side := side) hRead T hT z j
  rw [hTag] at hRoom
  exact hRoom

end ContinuousRectangleTilings.LiteralCohortTags

