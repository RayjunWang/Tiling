import Theorems.RectangleTilingsNativeEventCarrierReadback
import Theorems.RectangleTilingsStartingNativePartition
import Theorems.RectangleTilingsTwoSidedEventCoreUnion

/-! The projected native omissions are exactly the physical input and both kinds of core. -/
set_option autoImplicit false
set_option maxHeartbeats 5000000
noncomputable section

namespace ContinuousRectangleTilings.LiteralCohortTags

variable {ι : Type} (S : Finset ι) (level : ι → ℤ) (len : ι → ℕ) (start top : ℤ)

private def nativeDirectSlots (v : ↥S) : Finset ↥(startingCollarSlots S level len start top) := by
  classical
  exact Finset.univ.filter (fun t => eventOwner S level len start top t.val = v)

private theorem nativeDirectSlots_empty (v : ↥S)
    (h : eventMode S level len start top v.val ≠ .startingParked) :
    nativeDirectSlots S level len start top v = ∅ := by
  classical
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro t ht
  have hm := (Finset.mem_filter.mp ht).2
  exact h (congrArg Subtype.val hm ▸ ((mem_startingCollarSlots S level len start top).mp t.property).2)

private theorem nativeDirectSlots_singleton (v : ↥S) (t : ↥(startingCollarSlots S level len start top))
    (ht : eventOwner S level len start top t.val = v) :
    nativeDirectSlots S level len start top v = {t} := by
  classical
  ext u
  simp only [nativeDirectSlots, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
  constructor
  · intro hu
    apply Subtype.ext
    exact eventOwner_axis_injective S level len start top u.val t.val (hu.trans ht.symm)
      ((startingSlot_axis S level len start top u).trans (startingSlot_axis S level len start top t).symm)
  · rintro rfl
    exact ht

theorem actualNativeOmissions_cover
    (anchor : ι → Site 3) (s : ι → Fin 3 → Bool) (f L : ι → Fin 3 → ℕ)
    (C : ↥(startingCollarSlots S level len start top) → StartingColumnCollar)
    (path : Slot S level len start top → Finset (Site 3))
    (omitted : ↥S → Finset (Site 3)) :
    let own := eventOwner S level len start top
    let term (p : ι) := (eventMode S level len start top p).nativeTerminals (anchor p) (s p) (f p) (L p)
    (∀ t, (C t).anchor = anchor (own t.val).val ∧ (C t).reflected = s (own t.val).val ∧
      (C t).footprintWidth = f (own t.val).val ∧ (C t).carrierWidth = L (own t.val).val) →
    (∀ t, (C t).footprintWidth 1 + (C t).collarWidth 0 ≤ (C t).carrierWidth 1) →
    (∀ t, (C t).footprintWidth 2 + (C t).collarWidth 1 ≤ (C t).carrierWidth 2) →
    (∀ v : ↥S, eventMode S level len start top v.val ≠ .startingParked →
      omitted v = term v.val ∪ (nativeNodeSlots S level len start top v).biUnion path) →
    (∀ t, omitted (own t.val) =
      (((C t).original.footprint.finsetCells ∪ (C t).directBase) ∪ (C t).remainingG) ∪ path t.val) →
    Finset.univ.biUnion omitted =
      ((S.biUnion term) ∪ Finset.univ.biUnion path) ∪ Finset.univ.biUnion (fun t => (C t).directCore) := by
  classical
  intro own term hC hY hZ hOrd hStart
  have hEach (v : ↥S) : omitted v =
      (term v.val ∪ (nativeNodeSlots S level len start top v).biUnion path) ∪
        (nativeDirectSlots S level len start top v).biUnion (fun t => (C t).directCore) := by
    by_cases hm : eventMode S level len start top v.val = .startingParked
    · obtain ⟨t, ht, _⟩ := existsUnique_startingCollarSlot_of_owner S level len start top v hm
      have hold : own t.val = v := ht
      subst v
      have hSlot : nativeNodeSlots S level len start top (own t.val) = {t.val} := by
        ext u
        constructor
        · intro hu
          let a : ↥(nativeNodeSlots S level len start top (own t.val)) := ⟨u, hu⟩
          let b : ↥(nativeNodeSlots S level len start top (own t.val)) := ⟨t.val,
            (mem_nativeNodeSlots S level len start top).mpr rfl⟩
          have h := (startingSlot_nodeEquivUnit S level len start top t).injective
            (show (startingSlot_nodeEquivUnit S level len start top t) a =
              (startingSlot_nodeEquivUnit S level len start top t) b from Subsingleton.elim _ _)
          exact Finset.mem_singleton.mpr (congrArg Subtype.val h)
        · intro hu
          rw [Finset.mem_singleton.mp hu]
          exact (mem_nativeNodeSlots S level len start top).mpr rfl
      rw [nativeDirectSlots_singleton S level len start top _ t rfl, hSlot, Finset.singleton_biUnion,
        Finset.singleton_biUnion, hStart t]
      obtain ⟨ha, hs, hf, hl⟩ := hC t
      have hTerm : term (own t.val).val = (C t).original.footprint.finsetCells ∪ (C t).original.gTerminal := by
        change (eventMode S level len start top (own t.val).val).nativeTerminals
          (anchor (own t.val).val) (s (own t.val).val) (f (own t.val).val) (L (own t.val).val) = _
        rw [hm, ← ha, ← hs, ← hf, ← hl]
        rfl
      rw [hTerm]
      have h := (C t).gTerminal_union_directCore (hY t) (hZ t)
      rw [show ((C t).original.footprint.finsetCells ∪ (C t).original.gTerminal) ∪ path t.val ∪ (C t).directCore =
        ((C t).original.footprint.finsetCells ∪ ((C t).original.gTerminal ∪ (C t).directCore)) ∪ path t.val by ac_rfl, h]
      ac_rfl
    · rw [hOrd v hm, nativeDirectSlots_empty S level len start top v hm]
      simp
  rw [Finset.biUnion_congr rfl (fun v _ => hEach v)]
  ext x
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_union]
  constructor
  · rintro ⟨v, (ht | hp) | hd⟩
    · exact Or.inl (Or.inl ⟨v.val, v.property, ht⟩)
    · obtain ⟨t, _, ht⟩ := hp
      exact Or.inl (Or.inr ⟨t, ht⟩)
    · obtain ⟨t, _, ht⟩ := hd
      exact Or.inr ⟨t, ht⟩
  · rintro ((⟨p, hp, hx⟩ | ⟨t, ht⟩) | ⟨t, ht⟩)
    · exact ⟨⟨p, hp⟩, Or.inl (Or.inl hx)⟩
    · exact ⟨own t, Or.inl (Or.inr ⟨t, (mem_nativeNodeSlots S level len start top).mpr rfl, ht⟩)⟩
    · exact ⟨own t.val, Or.inr ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, ht⟩⟩

end ContinuousRectangleTilings.LiteralCohortTags

