import Theorems.RectangleTilingsNativeOwnerOmittedCover
import Theorems.RectangleTilingsActualEventNativeGeometry

/-! Physical containment readback for all omitted native pieces and exact trimmed slots. -/
set_option autoImplicit false
set_option maxHeartbeats 5000000
noncomputable section

namespace ContinuousRectangleTilings.LiteralCohortTags

/-- The exact source decomposition puts each old physical cut and native
path in its real selected rounded receiver. The witness omitting the
direct collar is checked against that same receiver. -/
theorem nativeOwnerOmitted_containment {ι : Type}
    (S : Finset ι) (level : ι → ℤ) (len : ι → ℕ) (start top : ℤ)
    (anchor : ι → Site 3) (side : ι → Fin 3 → Bool) (f L : ι → Fin 3 → ℕ)
    (R : ↥S → HalfOpenLatticeBox 3) (omitted : ↥S → Finset (Site 3))
    (path : Slot S level len start top → Finset (Site 3))
    (C : ↥(startingCollarSlots S level len start top) → StartingColumnCollar)
    (hSize : ∀ p ∈ S, ∀ j, f p j ≤ L p j) :
    let D := ↥(startingCollarSlots S level len start top)
    let own := eventOwner S level len start top
    let mode := eventMode S level len start top
    let A (p : ι) := openCornerArenas (anchor p) (side p) (f p) (L p)
    let F (p : ι) := (A p).footprint.finsetCells
    let carrier (p : ι) := (A p).carrier.finsetCells
    let terminal (p : ι) := (mode p).nativeTerminals (anchor p) (side p) (f p) (L p)
    (∀ v, mode v.val ≠ .startingParked → omitted v =
      terminal v.val ∪ (nativeNodeSlots S level len start top v).biUnion path) →
    (∀ (d : D), let v := own d.val
      omitted v = ((C d).original.footprint.finsetCells ∪ (C d).directBase ∪ (C d).remainingG) ∪ path d.val) →
    (∀ (d : D), (C d).original = A (own d.val).val) →
    (∀ (d : D), (C d).footprintWidth 1 + (C d).collarWidth 0 ≤ (C d).carrierWidth 1) →
    (∀ (d : D), (C d).footprintWidth 2 + (C d).collarWidth 1 ≤ (C d).carrierWidth 2) →
    (∀ v t, ((A v.val).terminalBoxes t).IsNestedIn (R v)) →
    (∀ t, path t ⊆ (R (own t)).finsetCells) →
    (∀ d, (C d).directBase ⊆ (R (own d.val)).finsetCells) →
    (∀ v, omitted v ⊆ (R v).finsetCells) ∧
    ∀ t, slotTrimmedInput S level len start top F carrier C t ∪ path t ⊆ (R (own t)).finsetCells := by
  classical
  intro D own mode A F carrier terminal hOrdinary hStarting hCar hY hZ hTerms hPath hDirect
  have hFoot (v : ↥S) : (F v.val) ⊆ (R v).finsetCells :=
    ((hTerms v 0).finsetCells_subset)
  have hG (v : ↥S) : (A v.val).gTerminal ⊆ (R v).finsetCells :=
    Finset.union_subset ((hTerms v 1).finsetCells_subset) ((hTerms v 2).finsetCells_subset)
  have hTerminal (v : ↥S) : terminal v.val ⊆ (R v).finsetCells := by
    cases h : mode v.val <;> simp only [terminal, h, OpenCornerExteriorMode.nativeTerminals]
    · exact hFoot v
    · exact hFoot v
    · exact Finset.union_subset (hFoot v) (hG v)
    · exact Finset.union_subset (hFoot v) (hG v)
  have hFar (d : D) : (C d).remainingG ⊆ (R (own d.val)).finsetCells := by
    have h := hG (own d.val)
    rw [← hCar d, ← (C d).directInput_union_remainingG (hY d) (hZ d)] at h
    exact Finset.subset_union_right.trans h
  constructor
  · intro v
    by_cases hv : mode v.val = .startingParked
    · obtain ⟨d, hd, _⟩ := existsUnique_startingCollarSlot_of_owner S level len start top v hv
      change own d.val = v at hd
      subst v
      rw [hStarting d]
      refine Finset.union_subset (Finset.union_subset (Finset.union_subset ?_ (hDirect d)) (hFar d)) (hPath d.val)
      rw [hCar d]
      exact hFoot (own d.val)
    · rw [hOrdinary v hv]
      refine Finset.union_subset (hTerminal v) (Finset.biUnion_subset.mpr ?_)
      intro t ht
      have he : own t = v := (mem_nativeNodeSlots S level len start top).mp ht
      exact he ▸ hPath t
  · intro t
    refine Finset.union_subset ?_ (hPath t)
    by_cases ht : t ∈ startingCollarSlots S level len start top
    · simpa only [slotTrimmedInput, dif_pos ht] using hFar ⟨t, ht⟩
    · rw [slotTrimmedInput, dif_neg ht]
      exact (slotRawInput_subset_nativeTerminals S level len start top F carrier anchor side f L
        (fun _ => rfl) (fun _ => rfl) hSize t).trans
        (hTerminal (own t))

end ContinuousRectangleTilings.LiteralCohortTags

