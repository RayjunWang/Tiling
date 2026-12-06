import Theorems.RectangleTilingsStartingDirectGuardEnclosure
import Theorems.RectangleTilingsActualStartingSlots
import Theorems.RectangleTilingsTwoSidedCohortCore

/-! One exact guard condition for every ordinary and direct port source in the common event atlas. -/
set_option autoImplicit false
set_option maxHeartbeats 4800000
noncomputable section

namespace ContinuousRectangleTilings.LiteralCohortTags

open StartingColumnCollar

theorem startingSlot_of_same_owner {ι : Type} (S : Finset ι)
    (level : ι → ℤ) (len : ι → ℕ) (start top : ℤ)
    (d : ↥(startingCollarSlots S level len start top)) (t : Slot S level len start top)
    (hOwner : eventOwner S level len start top t = eventOwner S level len start top d.val) :
    t = d.val := by
  apply eventOwner_axis_injective S level len start top t d.val hOwner
  rw [startingSlot_axis]
  have hm := eventMode_hasExit S level len start top t
  have hStart : eventMode S level len start top (eventOwner S level len start top d.val).val = .startingParked :=
    ((mem_startingCollarSlots S level len start top).mp d.property).2
  rw [hOwner, hStart] at hm
  exact hm

/-- The global starting-source guard follows from the same-owner term,
the clipped halo in its actual receiver, and disjointness of all other
native and regular pieces. The actual G tag is the only tag of a starting
owner, so no extra local pair-separation hypothesis is needed. -/
theorem startingGuard_avoids_actualCohortArenas {ι : Type}
    (S : Finset ι) (level : ι → ℤ) (len : ι → ℕ) (start top : ℤ)
    (B : HalfOpenLatticeBox 3) (R : ↥S → HalfOpenLatticeBox 3) (guard clear : ℤ)
    (F carrier : ι → Finset (Site 3))
    (C : ↥(startingCollarSlots S level len start top) → StartingColumnCollar)
    (path : Slot S level len start top → Finset (Site 3))
    (late : Cut S level len start top → Finset (Site 3))
    (hR : ∀ v, (R v).finsetCells ⊆ B.finsetCells)
    (hRPair : Pairwise fun v w => Disjoint (R v).finsetCells (R w).finsetCells)
    (hPath : ∀ t, slotTrimmedInput S level len start top F carrier C t ∪ path t ⊆
      (R (eventOwner S level len start top t)).finsetCells)
    (hDirect : ∀ d, (C d).directBase ⊆ (R (eventOwner S level len start top d.val)).finsetCells)
    (hLate : ∀ z v, Disjoint (late z) (R v).finsetCells)
    (hLateIn : ∀ z, late z ⊆ B.finsetCells) :
    let own := eventOwner S level len start top
    let D := ↥(startingCollarSlots S level len start top)
    let arena (z : Cut S level len start top) :=
      (groups S level len start top z).biUnion (slotTrimmedInput S level len start top F carrier C) ∪
        ((Finset.univ.biUnion fun t : CohortNative z => path t.val) ∪ late z)
    (∀ d : D, ∀ Q : HalfOpenLatticeBox 3, Q.finsetCells ⊆ (C d).directBase →
      (∀ j, Q.lower j < Q.upper j) →
      (if (C d).reflected 0 then Q.upper 0 + clear ≤ (C d).original.footprint.lower 0
        else (C d).original.footprint.upper 0 + clear ≤ Q.lower 0) →
      (Q.guardNeighborhood guard).finsetCells ∩ B.finsetCells ⊆ (R (own d.val)).finsetCells ∧
      Disjoint ((C d).remainingG ∪ path d.val) (Q.guardNeighborhood guard).finsetCells) →
    ∀ d : D, ∀ Q : HalfOpenLatticeBox 3, Q.finsetCells ⊆ (C d).directBase →
      (∀ j, Q.lower j < Q.upper j) →
      (if (C d).reflected 0 then Q.upper 0 + clear ≤ (C d).original.footprint.lower 0
        else (C d).original.footprint.upper 0 + clear ≤ Q.lower 0) →
      (∀ z, Disjoint (arena z) (Q.guardNeighborhood guard).finsetCells) ∧
        (∀ e ≠ d, Disjoint (C e).directBase (Q.guardNeighborhood guard).finsetCells) := by
  classical
  intro own D arena hLocal d Q hFit hPos hClear
  obtain ⟨hClip, hSame⟩ := hLocal d Q hFit hPos hClear
  let halo := (Q.guardNeighborhood guard).finsetCells
  have hOther (U : Finset (Site 3)) (hUb : U ⊆ B.finsetCells)
      (hUR : Disjoint U (R (own d.val)).finsetCells) : Disjoint U halo :=
    Finset.disjoint_left.mpr fun x hx hq =>
      Finset.disjoint_left.mp hUR hx (hClip (Finset.mem_inter.mpr ⟨hq, hUb hx⟩))
  have hAt (t : Slot S level len start top) :
      Disjoint (slotTrimmedInput S level len start top F carrier C t ∪ path t) halo := by
    by_cases he : own t = own d.val
    · have ht := startingSlot_of_same_owner S level len start top d t he
      subst t
      simpa only [slotTrimmedInput, dif_pos d.property] using hSame
    · exact hOther _ ((hPath t).trans (hR (own t))) ((hRPair he).mono_left (hPath t))
  constructor
  · intro z
    apply Finset.disjoint_left.mpr
    intro x hx hq
    change x ∈ (groups S level len start top z).biUnion (slotTrimmedInput S level len start top F carrier C) ∪
      ((Finset.univ.biUnion fun t : CohortNative z => path t.val) ∪ late z) at hx
    rcases Finset.mem_union.mp hx with hi | hx
    · obtain ⟨t, _, ht⟩ := Finset.mem_biUnion.mp hi
      exact Finset.disjoint_left.mp (hAt t) (Finset.mem_union_left _ ht) hq
    · rcases Finset.mem_union.mp hx with hp | hl
      · obtain ⟨t, _, ht⟩ := Finset.mem_biUnion.mp hp
        exact Finset.disjoint_left.mp (hAt t.val) (Finset.mem_union_right _ ht) hq
      · exact Finset.disjoint_left.mp (hOther _ (hLateIn z) (hLate z _)) hl hq
  · intro e he
    have hne : own e.val ≠ own d.val := fun eq =>
      he (Subtype.ext (startingSlot_of_same_owner S level len start top d e.val eq))
    exact hOther _ ((hDirect e).trans (hR _)) ((hRPair hne).mono_left (hDirect e))

end ContinuousRectangleTilings.LiteralCohortTags

