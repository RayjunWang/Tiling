import Theorems.RectangleTilingsCausalHoldingRoomCatalogue
import Theorems.RectangleTilingsChronologyEndpointPlacement

/-! Keep the actual ordinary room atlas and the cap's fixed initial stock
through each chronological cell. The right state reads its machine phase
from the periodic dual of the inward arrays. -/
set_option autoImplicit false
set_option maxHeartbeats 7400000
noncomputable section

namespace ContinuousRectangleTilings.ProjectedArray

open scoped Classical

structure CausalOrdinaryArrayState {P : Finset (Box 4)} {movie : Fin 4} {scale : ℕ} {M : ℕ+} {events : ℕ}
    (room : MovieEndpointTag M events → HalfOpenLatticeBox 3) (reverse : Bool)
    (mesh gap slotsPerBirth arraysPerSlot : ℕ) (cap : ArrayBoundary P movie scale) (k : ℕ)
    (held : ArrayBoundary P movie scale) where
  ordinary : ArrayBoundary P movie scale
  catalogue : CausalHoldingRoomCatalogue room mesh gap ordinary
  split : held.carriers = cap.carriers ∪ ordinary.carriers
  ordinaryOrigin : ∀ z : catalogue.Slot, ∃ e : Fin events, (catalogue.owner z).1 = some e ∧ e.val < k
  slots : Fintype.card catalogue.Slot ≤ k * slotsPerBirth
  arrays : ∀ z : catalogue.Slot, (catalogue.template z).carriers.card ≤ arraysPerSlot
  placement : EndpointArrayPlacement.BeforeCell room reverse gap k
    (if reverse then held.waitingDual M else held)

namespace CausalOrdinaryArrayState

variable {P : Finset (Box 4)} {movie : Fin 4} {scale : ℕ} {M : ℕ+} {events : ℕ}
  {room : MovieEndpointTag M events → HalfOpenLatticeBox 3} {reverse : Bool}
  {mesh gap slotsPerBirth arraysPerSlot : ℕ} {cap held born next : ArrayBoundary P movie scale} {k : ℕ}

def start (hPlace : EndpointArrayPlacement.BeforeCell room reverse gap 0
      (if reverse then cap.waitingDual M else cap)) :
    CausalOrdinaryArrayState room reverse mesh gap slotsPerBirth arraysPerSlot cap 0 cap where
  ordinary := ArrayBoundary.empty P movie scale
  catalogue := CausalHoldingRoomCatalogue.empty
  split := by simp [ArrayBoundary.empty]
  ordinaryOrigin z := Empty.elim z
  slots := by simp [CausalHoldingRoomCatalogue.empty]
  arrays z := Empty.elim z
  placement := hPlace

def wait (X : CausalOrdinaryArrayState room reverse mesh gap slotsPerBirth arraysPerSlot cap k held) :
    CausalOrdinaryArrayState room reverse mesh gap slotsPerBirth arraysPerSlot cap (k + 1) held where
  ordinary := X.ordinary
  catalogue := X.catalogue
  split := X.split
  ordinaryOrigin := fun z => by
    obtain ⟨e, he, h⟩ := X.ordinaryOrigin z
    exact ⟨e, he, h.trans_le (Nat.le_succ _)⟩
  slots := X.slots.trans (Nat.mul_le_mul_right _ (Nat.le_succ _))
  arrays := X.arrays
  placement := EndpointArrayPlacement.beforeCell_wait X.placement

theorem total_count (X : CausalOrdinaryArrayState room reverse mesh gap slotsPerBirth arraysPerSlot cap k held) :
    held.carriers.card ≤ cap.carriers.card + k * slotsPerBirth * arraysPerSlot := by
  have h : X.ordinary.carriers.card ≤ Fintype.card X.catalogue.Slot * arraysPerSlot := by
    rw [X.catalogue.covers]
    apply Finset.card_biUnion_le_card_mul
    intro z _
    exact X.arrays z
  rw [X.split]
  exact (Finset.card_union_le _ _).trans
    (Nat.add_le_add_left (h.trans (Nat.mul_le_mul_right _ X.slots)) _)

theorem support_read (X : CausalOrdinaryArrayState room reverse mesh gap slotsPerBirth arraysPerSlot cap k held) :
    held.footprintSupport = cap.footprintSupport ∪ X.ordinary.footprintSupport := by
  unfold ArrayBoundary.footprintSupport
  rw [X.split, Finset.union_biUnion]
  rfl

def afterBirth (X : CausalOrdinaryArrayState room reverse mesh gap slotsPerBirth arraysPerSlot cap k held)
    (event : Fin events) (hIndex : event.val = k)
    (R : CausalHoldingRoomCatalogue room mesh gap born)
    (hOrigin : ∀ z : R.Slot, (R.owner z).1 = some event)
    (hSlots : Fintype.card R.Slot ≤ slotsPerBirth) (hArrays : ∀ z, (R.template z).carriers.card ≤ arraysPerSlot)
    (hRoom : Pairwise fun a b => (room a).SeparatedBy (room b) 1)
    (hPlace : ∃ Y : EndpointArrayPlacement room reverse gap (if reverse then born.waitingDual M else born),
      ∀ p ∈ born.carriers, (Y.tag p).1 = some event)
    (hDis : Disjoint held.carriers born.carriers) (hKeys : next.carriers = held.carriers ∪ born.carriers)
    (hOld : ∀ p ∈ held.carriers, Nat.ModEq M (next.height p) (held.height p))
    (hNew : ∀ p ∈ born.carriers, next.height p = born.height p) :
    CausalOrdinaryArrayState room reverse mesh gap slotsPerBirth arraysPerSlot cap (k + 1) next := by
  have hSub : X.ordinary.carriers ∪ born.carriers ⊆ next.carriers := by
    rw [hKeys, X.split]
    intro p hp
    rcases Finset.mem_union.mp hp with h | h
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ h)
    · exact Finset.mem_union_right _ h
  let combined : ArrayBoundary P movie scale :=
    ⟨X.ordinary.carriers ∪ born.carriers, next.height, fun p hp q hq h => next.disjoint (hSub hp) (hSub hq) h⟩
  have hFresh (z : X.catalogue.Slot) (u : R.Slot) : X.catalogue.owner z ≠ R.owner u := by
    intro he
    obtain ⟨e, he', hEarly⟩ := X.ordinaryOrigin z
    have h := Option.some.inj (he'.symm.trans ((congrArg Prod.fst he).trans (hOrigin u)))
    exact (ne_of_lt hEarly) ((congrArg Fin.val h).trans hIndex)
  let H := X.catalogue.append (next := combined) R (X.catalogue.rooms_apart_of_distinct_compartments R hRoom hFresh) rfl
  refine ⟨combined, H, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hKeys, X.split]
    change (_ ∪ _) ∪ _ = _ ∪ (_ ∪ _)
    ac_rfl
  · rintro (z | u)
    · obtain ⟨e, he, hEarly⟩ := X.ordinaryOrigin z
      exact ⟨e, he, hEarly.trans_le (Nat.le_succ _)⟩
    · exact ⟨event, hOrigin u, hIndex ▸ Nat.lt_succ_self event.val⟩
  · change Fintype.card (X.catalogue.Slot ⊕ R.Slot) ≤ _
    rw [Fintype.card_sum, Nat.succ_mul]
    exact Nat.add_le_add X.slots hSlots
  · rintro (z | u)
    · exact X.arrays z
    · exact hArrays u
  · have hPrior := X.placement
    cases reverse
    · obtain ⟨Y, hY⟩ := hPlace
      exact hIndex ▸ EndpointArrayPlacement.beforeCell_after_birth event (hIndex.symm ▸ hPrior)
        Y hY hDis hKeys hOld hNew
    · obtain ⟨Y, hY⟩ := hPlace
      exact hIndex ▸ EndpointArrayPlacement.beforeCell_after_reflected_birth event
        (hIndex.symm ▸ hPrior) Y hY hDis hKeys hOld hNew

end CausalOrdinaryArrayState
end ContinuousRectangleTilings.ProjectedArray
