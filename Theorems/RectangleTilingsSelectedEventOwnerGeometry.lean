import Theorems.RectangleTilingsNativeOwnerOmittedContainment
import Theorems.RectangleTilingsActualEventNativePieces

/-! Flatten the actual ordinary and starting receiver certificates over the original event tags. -/
set_option autoImplicit false
set_option maxHeartbeats 6000000
noncomputable section

namespace ContinuousRectangleTilings.LiteralCohortTags

theorem selectedReceiverNativeGeometry {ι : Type}
    (S : Finset ι) (level : ι → ℤ) (len : ι → ℕ) (start top : ℤ)
    (anchor : ι → Site 3) (side : ι → Fin 3 → Bool) (f L : ι → Fin 3 → ℕ)
    (R : ↥S → HalfOpenLatticeBox 3) (omitted : ↥S → Finset (Site 3))
    (path : Slot S level len start top → Finset (Site 3))
    (C : ↥(startingCollarSlots S level len start top) → StartingColumnCollar) :
    let D := ↥(startingCollarSlots S level len start top)
    let own := eventOwner S level len start top
    let mode := eventMode S level len start top
    let slots (v : ↥S) := ↥(nativeNodeSlots S level len start top v)
    let terminal (v : ↥S) := (mode v.val).nativeTerminals (anchor v.val) (side v.val) (f v.val) (L v.val)
    let occupied (d : D) := (C d).original.footprint.finsetCells ∪ (C d).directBase ∪ (C d).remainingG
    (∀ v, mode v.val ≠ .startingParked → omitted v = terminal v ∪ (nativeNodeSlots S level len start top v).biUnion path) →
    (∀ d : D, omitted (own d.val) = occupied d ∪ path d.val) →
    (∀ d : D, (C d).original = openCornerArenas (anchor (own d.val).val) (side (own d.val).val) (f (own d.val).val) (L (own d.val).val)) →
    (∀ d : D, (C d).footprintWidth 1 + (C d).collarWidth 0 ≤ (C d).carrierWidth 1) →
    (∀ d : D, (C d).footprintWidth 2 + (C d).collarWidth 1 ≤ (C d).carrierWidth 2) →
    (∀ v, mode v.val ≠ .startingParked →
      (∀ t : slots v, path t.val ⊆ (R v).finsetCells ∧ Disjoint (terminal v) (path t.val)) ∧
      (Pairwise fun t u : slots v => Disjoint (path t.val) (path u.val)) ∧ terminal v ⊆ (R v).finsetCells) →
    (∀ d : D, omitted (own d.val) ⊆ (R (own d.val)).finsetCells ∧ Disjoint (occupied d) (path d.val)) →
    (∀ v, omitted v ⊆ (R v).finsetCells) ∧
    (∀ v, terminal v ⊆ (R v).finsetCells) ∧
    (∀ t, path t ⊆ (R (own t)).finsetCells ∧ Disjoint (terminal (own t)) (path t)) ∧
    (∀ t u, t ≠ u → own t = own u → Disjoint (path t) (path u)) ∧
    ∀ d : D, (C d).directBase ⊆ (R (own d.val)).finsetCells ∧ Disjoint (C d).directBase (path d.val) := by
  classical
  intro D own mode slots terminal occupied hOrd hStart hC hY hZ hOrdFit hStartFit
  have hOcc (d : D) : occupied d ⊆ (R (own d.val)).finsetCells ∧
      path d.val ⊆ (R (own d.val)).finsetCells := by
    have h := (hStartFit d).1
    rw [hStart d] at h
    exact ⟨Finset.subset_union_left.trans h, Finset.subset_union_right.trans h⟩
  have hStartTerm (d : D) : terminal (own d.val) ⊆ occupied d := by
    have hm := ((mem_startingCollarSlots S level len start top).mp d.property).2
    have hEq : terminal (own d.val) = (C d).original.footprint.finsetCells ∪ (C d).original.gTerminal := by
      change (mode (own d.val).val).nativeTerminals _ _ _ _ = _
      change mode (own d.val).val = .startingParked at hm
      rw [hm, hC d]
      rfl
    unfold occupied
    rw [hEq, (C d).terminal_and_directCore_eq (hY d) (hZ d)]
    exact Finset.subset_union_left
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro v
    by_cases hm : mode v.val = .startingParked
    · obtain ⟨d, he, _⟩ := existsUnique_startingCollarSlot_of_owner S level len start top v hm
      change own d.val = v at he
      rw [← he]
      exact (hStartFit d).1
    · obtain ⟨ht, _, hterm⟩ := hOrdFit v hm
      rw [hOrd v hm]
      refine Finset.union_subset hterm (Finset.biUnion_subset.mpr ?_)
      intro t h
      exact (ht ⟨t, h⟩).1
  · intro v
    by_cases hm : mode v.val = .startingParked
    · obtain ⟨d, he, _⟩ := existsUnique_startingCollarSlot_of_owner S level len start top v hm
      change own d.val = v at he
      rw [← he]
      exact (hStartTerm d).trans (hOcc d).1
    · exact (hOrdFit v hm).2.2
  · intro t
    by_cases hm : mode (own t).val = .startingParked
    · obtain ⟨d, he, _⟩ := existsUnique_startingCollarSlot_of_owner S level len start top (own t) hm
      have h := eq_startingSlot_of_sameOwner S level len start top d t he.symm
      subst t
      exact ⟨(hOcc d).2, (hStartFit d).2.mono_left (hStartTerm d)⟩
    · exact (hOrdFit (own t) hm).1 ⟨t, (mem_nativeNodeSlots S level len start top).mpr rfl⟩
  · intro t u htu he
    by_cases hm : mode (own t).val = .startingParked
    · obtain ⟨d, hd, _⟩ := existsUnique_startingCollarSlot_of_owner S level len start top (own t) hm
      exact (htu ((eq_startingSlot_of_sameOwner S level len start top d t hd.symm).trans
        (eq_startingSlot_of_sameOwner S level len start top d u (he.symm.trans hd.symm)).symm)).elim
    · let x : slots (own t) := ⟨t, (mem_nativeNodeSlots S level len start top).mpr rfl⟩
      let y : slots (own t) := ⟨u, (mem_nativeNodeSlots S level len start top).mpr he.symm⟩
      exact (hOrdFit (own t) hm).2.1 (show x ≠ y from fun h => htu (congrArg Subtype.val h))
  · intro d
    have h : (C d).directBase ⊆ occupied d :=
      Finset.subset_union_right.trans Finset.subset_union_left
    exact ⟨h.trans (hOcc d).1, (hStartFit d).2.mono_left h⟩

end ContinuousRectangleTilings.LiteralCohortTags

