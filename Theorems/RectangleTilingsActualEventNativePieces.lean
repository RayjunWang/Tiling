import Theorems.RectangleTilingsActualEventStreamGuards

/-! Read the event compiler's local support hypotheses from the protected native nodes. -/
set_option autoImplicit false
set_option maxHeartbeats 5400000
noncomputable section

namespace ContinuousRectangleTilings.LiteralCohortTags

variable {ι : Type}

theorem eq_startingSlot_of_sameOwner
    (S : Finset ι) (level : ι → ℤ) (len : ι → ℕ) (start top : ℤ)
    (i : ↥(startingCollarSlots S level len start top)) (t : Slot S level len start top)
    (he : eventOwner S level len start top t = eventOwner S level len start top i.val) : t = i.val := by
  let v := eventOwner S level len start top i.val
  let a : ↥(nativeNodeSlots S level len start top v) :=
    ⟨t, (mem_nativeNodeSlots S level len start top).mpr he⟩
  let b : ↥(nativeNodeSlots S level len start top v) :=
    ⟨i.val, (mem_nativeNodeSlots S level len start top).mpr rfl⟩
  have h : a = b := (startingSlot_nodeEquivUnit S level len start top i).injective (Subsingleton.elim _ _)
  exact congrArg Subtype.val h

theorem actualEventNativePieces_geometry [DecidableEq ι]
    (S : Finset ι) (level : ι → ℤ) (len : ι → ℕ) (start : ℤ) (H : ℕ)
    (anchor : ι → Site 3) (side : ι → Fin 3 → Bool) (f L : ι → Fin 3 → ℕ)
    (R : ↥S → HalfOpenLatticeBox 3)
    (hSize : ∀ p ∈ S, ∀ j, f p j ≤ L p j) :
    let top := start + (H : ℤ)
    let D := ↥(startingCollarSlots S level len start top)
    let own := eventOwner S level len start top
    let A (p : ι) := openCornerArenas (anchor p) (side p) (f p) (L p)
    let F (p : ι) := (A p).footprint.finsetCells
    let carrier (p : ι) := (A p).carrier.finsetCells
    let terminals (v : ↥S) := (eventMode S level len start top v.val).nativeTerminals
      (anchor v.val) (side v.val) (f v.val) (L v.val)
    ∀ (C : D → StartingColumnCollar) (path : Slot S level len start top → Finset (Site 3)),
      let input := slotTrimmedInput S level len start top F carrier C
      let direct (t : D) := (C t).directBase
      let parked (v : ↥S) :=
        if v.val ∈ parkedBandPorts S start H level len then F v.val else ∅
      (∀ t, (C t).original.gTerminal = slotRawInput S level len start top F carrier t.val) →
      (∀ t, (C t).original.footprint.finsetCells = F (own t.val).val) →
      (∀ t, (C t).footprintWidth 1 + (C t).collarWidth 0 ≤ (C t).carrierWidth 1) →
      (∀ t, (C t).footprintWidth 2 + (C t).collarWidth 1 ≤ (C t).carrierWidth 2) →
      (∀ v, terminals v ⊆ (R v).finsetCells) →
      (∀ t, path t ⊆ (R (own t)).finsetCells ∧ Disjoint (terminals (own t)) (path t)) →
      (∀ t u, t ≠ u → own t = own u → Disjoint (path t) (path u)) →
      (∀ i, direct i ⊆ (R (own i.val)).finsetCells ∧ Disjoint (direct i) (path i.val)) →
      (∀ t, input t ∪ path t ⊆ (R (own t)).finsetCells) ∧
      (∀ i, direct i ⊆ (R (own i.val)).finsetCells) ∧
      (∀ v, parked v ⊆ (R v).finsetCells) ∧
      (∀ t u, t ≠ u → own t = own u → Disjoint (input t ∪ path t) (input u ∪ path u)) ∧
      Function.Injective (fun i : D => own i.val) ∧
      (∀ i t, own i.val = own t → Disjoint (direct i) (input t ∪ path t)) ∧
      (∀ t, Disjoint (input t ∪ path t) (parked (own t))) ∧
      (∀ i, Disjoint (direct i) (parked (own i.val))) ∧
      (∀ t, Disjoint (input t) (path t)) ∧
      Finset.univ.biUnion parked = (parkedBandPorts S start H level len).biUnion F := by
  classical
  intro top D own A F carrier terminals C path input direct parked hC hF hY hZ hTerm hPath hPathPair hDirect
  have hFoot (v : ↥S) : F v.val ⊆ terminals v :=
    (eventMode S level len start top v.val).fInput_subset_nativeTerminals
      (anchor v.val) (side v.val) (f v.val) (L v.val)
  have hRaw (t : Slot S level len start top) : input t ⊆ slotRawInput S level len start top F carrier t :=
    slotTrimmedInput_subset_raw S level len start top F carrier C hC hY hZ t
  have hInput (t : Slot S level len start top) : input t ⊆ terminals (own t) :=
    (hRaw t).trans (slotRawInput_subset_nativeTerminals S level len start top F carrier
      anchor side f L (fun _ => rfl) (fun _ => rfl) hSize t)
  have hIp (t : Slot S level len start top) : Disjoint (input t) (path t) :=
    (hPath t).2.mono_left (hInput t)
  have hParkFoot (v : ↥S) : parked v ⊆ F v.val := by
    by_cases hp : v.val ∈ parkedBandPorts S start H level len
    · simp [parked, hp]
    · simp [parked, hp]
  refine ⟨fun t => Finset.union_subset ((hInput t).trans (hTerm (own t))) (hPath t).1,
    fun i => (hDirect i).1, fun v => (hParkFoot v).trans ((hFoot v).trans (hTerm v)),
    ?_, ?_, ?_, ?_, ?_, hIp, ?_⟩
  · intro t u hne he
    refine Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_right.mpr ⟨?_, ?_⟩,
      Finset.disjoint_union_right.mpr ⟨?_, hPathPair t u hne he⟩⟩
    · exact (slotRawInput_disjoint_sameOwner S level len start top F carrier hne he).mono (hRaw t) (hRaw u)
    · exact (hPath u).2.mono_left (he ▸ hInput t)
    · exact ((hPath t).2.mono_left (he.symm ▸ hInput u)).symm
  · intro i j he
    exact Subtype.ext (eq_startingSlot_of_sameOwner S level len start top j i.val he)
  · intro i t he
    have ht := eq_startingSlot_of_sameOwner S level len start top i t he.symm
    subst t
    have hRead : input i.val = (C i).remainingG := by
      unfold input slotTrimmedInput
      rw [dif_pos i.property]
    exact Finset.disjoint_union_right.mpr ⟨hRead.symm ▸ (C i).directBase_disjoint_remainingG, (hDirect i).2⟩
  · intro t
    refine Finset.disjoint_union_left.mpr ⟨?_, ((hPath t).2.mono_left ((hParkFoot (own t)).trans (hFoot (own t)))).symm⟩
    by_cases hp : (own t).val ∈ parkedBandPorts S start H level len
    · exact (slotRawInput_disjoint_parkedFootprint S level len start top F carrier rfl t hp).mono
        (hRaw t) (hParkFoot (own t))
    · simp [parked, hp]
  · intro i
    exact ((C i).directBase_disjoint_footprint).mono_right ((hParkFoot (own i.val)).trans (show F (own i.val).val ⊆ (C i).original.footprint.finsetCells from (hF i).symm ▸ Finset.Subset.refl _))
  · ext x
    constructor
    · intro h
      obtain ⟨v, _, hv⟩ := Finset.mem_biUnion.mp h
      by_cases hp : v.val ∈ parkedBandPorts S start H level len
      · exact Finset.mem_biUnion.mpr ⟨v.val, hp, hParkFoot v hv⟩
      · simp [parked, hp] at hv
    · intro h
      obtain ⟨p, hp, hxp⟩ := Finset.mem_biUnion.mp h
      refine Finset.mem_biUnion.mpr ⟨⟨p, (Finset.mem_filter.mp hp).1⟩, Finset.mem_univ _, ?_⟩
      simpa [parked, hp] using hxp

end ContinuousRectangleTilings.LiteralCohortTags

