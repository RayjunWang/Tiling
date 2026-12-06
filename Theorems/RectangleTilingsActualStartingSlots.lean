import Theorems.RectangleTilingsStartingCutPartition
import Theorems.RectangleTilingsNativeNodeSlots

/-! A direct starting collar belongs to the unique literal G branch. -/
set_option autoImplicit false
set_option maxHeartbeats 2850000
noncomputable section

namespace ContinuousRectangleTilings.LiteralCohortTags

variable {ι : Type} (S : Finset ι) (level : ι → ℤ) (len : ι → ℕ) (start top : ℤ)

theorem mem_startingCollarSlots {t : Slot S level len start top} :
    t ∈ startingCollarSlots S level len start top ↔ t.val.2 = false ∧
      eventMode S level len start top t.val.1 = .startingParked := by
  classical
  simp [startingCollarSlots]

theorem startingSlot_axis (t : ↥(startingCollarSlots S level len start top)) :
    axis S level len start top t.val = 1 := by
  have h := ((mem_startingCollarSlots S level len start top).mp t.property).1
  simp [axis, h]

/-- Each actual starting-parked node has exactly the one G continuation
used by the direct collar construction. -/
def startingSlot_nodeEquivUnit (t : ↥(startingCollarSlots S level len start top)) :
    ↥(nativeNodeSlots S level len start top (eventOwner S level len start top t.val)) ≃ Unit := by
  let owner := eventOwner S level len start top t.val
  let here : ↥(nativeNodeSlots S level len start top owner) :=
    ⟨t.val, (mem_nativeNodeSlots S level len start top).mpr rfl⟩
  have hMode : eventMode S level len start top owner.val = .startingParked :=
    ((mem_startingCollarSlots S level len start top).mp t.property).2
  obtain ⟨hTag, hInj, _⟩ := nativeNodeSlots_modes S level len start top owner
  refine ⟨fun _ => (), fun _ => here, ?_, fun x => Subsingleton.elim _ x⟩
  intro x
  apply hInj
  have hx := (hTag (axis S level len start top x.val)).mpr ⟨x, rfl⟩
  rw [hMode] at hx
  have hh : axis S level len start top x.val = 1 := by
    have h : ∀ j : Fin 3, OpenCornerExteriorMode.startingParked.hasExit j → j = 1 := by
      intro j hj
      fin_cases j <;> simp_all [OpenCornerExteriorMode.hasExit]
    exact h _ hx
  exact (startingSlot_axis S level len start top t).trans hh.symm

/-- The selected starting collar trims precisely the literal physical G
complement in the refined compiler's input convention. -/
theorem startingSlot_originalG_eq_slotRawInput
    (anchor : ι → Site 3) (side : ι → Fin 3 → Bool) (f L : ι → Fin 3 → ℕ)
    (w u : ↥(startingCollarSlots S level len start top) → Fin 2 → ℕ)
    (hFit : ∀ p ∈ S, ∀ j, f p j ≤ L p j)
    (t : ↥(startingCollarSlots S level len start top)) :
    let A (p : ι) := openCornerArenas (anchor p) (side p) (f p) (L p)
    let F (p : ι) := (A p).footprint.finsetCells
    let carrier (p : ι) := (A p).carrier.finsetCells
    let p := t.val.val.1
    let C : StartingColumnCollar := ⟨anchor p, side p, f p, L p, w t, u t⟩
    C.original.gTerminal = slotRawInput S level len start top F carrier t.val := by
  intro A F carrier p C
  have h := ((mem_startingCollarSlots S level len start top).mp t.property).1
  have hp : p ∈ S := (mem_tags.mp t.val.property).1
  have hEq := (openCornerArenas_partitions (anchor p) (side p) (f p) (L p) (hFit p hp)).gTerminal_eq
  change (A p).gTerminal = if t.val.val.2 then F p else carrier p \ F p
  simp only [h, Bool.false_eq_true, if_false]
  exact hEq

end ContinuousRectangleTilings.LiteralCohortTags
