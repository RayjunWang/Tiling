import Theorems.RectangleTilingsActualEventNativeGeometry
import Theorems.RectangleTilingsStartingStreamEnclosure

/-! Protect an actual starting stream against all regular and direct event pieces. -/
set_option autoImplicit false
set_option maxHeartbeats 4500000
noncomputable section

namespace ContinuousRectangleTilings

theorem StartingColumnCollar.streamGuard_tangentBounds (C : StartingColumnCollar)
    (Q : HalfOpenLatticeBox 3) (hSame : C.extensionWidth 0 = C.extensionWidth 1)
    (hQ : Q.finsetCells ⊆ C.directBase) (hPos : ∀ j, Q.lower j < Q.upper j) :
    if C.reflected 1 then C.anchor 1 - ((C.footprintWidth 1 : ℤ) + C.collarWidth 0) ≤ Q.lower 1
      else Q.upper 1 ≤ C.anchor 1 + (C.footprintWidth 1 : ℤ) + C.collarWidth 0 := by
  have h := HalfOpenLatticeBox.endpoint_bounds_of_finset_subset hPos
    (hQ.trans (C.directBase_subset_extent hSame)) 1
  cases hs : C.reflected 1 <;>
    simp [openCornerBox, StartingColumnCollar.directExtent, hs, Nat.cast_add] at h ⊢ <;> omega

namespace LiteralCohortTags

theorem actualEventArenas_avoid_directStreamGuard {ι U : Type} [Fintype U]
    (S : Finset ι) (level : ι → ℤ) (len : ι → ℕ) (start top : ℤ)
    (B : HalfOpenLatticeBox 3) (R : ↥S → HalfOpenLatticeBox 3)
    (input path : Slot S level len start top → Finset (Site 3))
    (late : Cut S level len start top → Finset (Site 3))
    (direct : U → Finset (Site 3)) (directOwner : U → ↥S)
    (u : U) (Q : HalfOpenLatticeBox 3) (guard : ℤ)
    (hOwnerApart : Pairwise fun v w => (R v).SeparatedBy (R w) 1)
    (hR : ∀ v, (R v).IsNestedIn B)
    (hSlot : ∀ t, input t ∪ path t ⊆ (R (eventOwner S level len start top t)).finsetCells)
    (hDirect : ∀ d, direct d ⊆ (R (directOwner d)).finsetCells)
    (hInj : Function.Injective directOwner)
    (hLate : ∀ z, late z ⊆ B.finsetCells)
    (hLateOwner : ∀ z v, Disjoint (late z) (R v).finsetCells)
    (hClip : (Q.guardNeighborhood guard).finsetCells ∩ B.finsetCells ⊆ (R (directOwner u)).finsetCells)
    (hLocal : ∀ t, eventOwner S level len start top t = directOwner u →
      Disjoint (input t ∪ path t) (Q.guardNeighborhood guard).finsetCells) :
    let core (z : Cut S level len start top) := ((groups S level len start top z).biUnion path) ∪ late z
    let arena (z : Cut S level len start top) := ((groups S level len start top z).biUnion input) ∪ core z
    (∀ z, Disjoint (arena z) (Q.guardNeighborhood guard).finsetCells) ∧
      (∀ d ≠ u, Disjoint (direct d) (Q.guardNeighborhood guard).finsetCells) := by
  classical
  intro core arena
  have hAway (v : ↥S) (hne : v ≠ directOwner u) :
      Disjoint (R v).finsetCells (Q.guardNeighborhood guard).finsetCells := by
    apply Finset.disjoint_left.mpr
    intro x hx hq
    exact Finset.disjoint_left.mp ((hOwnerApart hne).disjoint_finsetCells (by norm_num)) hx
      (hClip (Finset.mem_inter.mpr ⟨hq, (hR v).finsetCells_subset hx⟩))
  have hSlotAway (t : Slot S level len start top) :
      Disjoint (input t ∪ path t) (Q.guardNeighborhood guard).finsetCells := by
    by_cases he : eventOwner S level len start top t = directOwner u
    · exact hLocal t he
    · exact (hAway _ he).mono_left (hSlot t)
  refine ⟨?_, fun d hne => (hAway _ (fun h => hne (hInj h))).mono_left (hDirect d)⟩
  intro z
  apply Finset.disjoint_left.mpr
  intro x hz hq
  rcases Finset.mem_union.mp hz with hin | hc
  · obtain ⟨t, _, ht⟩ := Finset.mem_biUnion.mp hin
    exact Finset.disjoint_left.mp (hSlotAway t) (Finset.mem_union_left _ ht) hq
  · rcases Finset.mem_union.mp hc with hp | hl
    · obtain ⟨t, _, ht⟩ := Finset.mem_biUnion.mp hp
      exact Finset.disjoint_left.mp (hSlotAway t) (Finset.mem_union_right _ ht) hq
    · exact Finset.disjoint_left.mp (hLateOwner z (directOwner u)) hl
        (hClip (Finset.mem_inter.mpr ⟨hq, hLate z hl⟩))

end LiteralCohortTags

end ContinuousRectangleTilings

