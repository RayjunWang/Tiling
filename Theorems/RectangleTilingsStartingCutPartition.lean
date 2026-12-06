import Theorems.RectangleTilingsStartingCollarStage
import Theorems.RectangleTilingsActualEventTagModes

/-! The literal cut inventory after splitting off each starting collar. -/
set_option autoImplicit false
set_option maxHeartbeats 2500000
noncomputable section

namespace ContinuousRectangleTilings.LiteralCohortTags

variable {ι : Type} (S : Finset ι) (level : ι → ℤ) (len : ι → ℕ) (start top : ℤ)

def startingCollarSlots : Finset (Slot S level len start top) := by
  classical
  exact Finset.univ.filter fun t => t.val.2 = false ∧
    eventMode S level len start top t.val.1 = .startingParked

def slotCut (t : Slot S level len start top) : Cut S level len start top :=
  ⟨height level len t.val, Finset.mem_image.mpr ⟨t.val, t.property, rfl⟩⟩

def slotRawInput (F carrier : ι → Finset (Site 3)) (t : Slot S level len start top) : Finset (Site 3) :=
  if t.val.2 then F t.val.1 else carrier t.val.1 \ F t.val.1

def slotTrimmedInput (F carrier : ι → Finset (Site 3))
    (C : ↥(startingCollarSlots S level len start top) → StartingColumnCollar)
    (t : Slot S level len start top) : Finset (Site 3) := by
  classical
  exact if h : t ∈ startingCollarSlots S level len start top then (C ⟨t, h⟩).remainingG
    else slotRawInput S level len start top F carrier t

/-- Every literal physical prefix is covered exactly after separating the
ordinary cohort and all direct starting collars at its assigned height. -/
theorem refined_startingCut_prefix_eq
    (F carrier : ι → Finset (Site 3))
    (C : ↥(startingCollarSlots S level len start top) → StartingColumnCollar)
    (hRead : ∀ t, (C t).original.gTerminal = slotRawInput S level len start top F carrier t.val)
    (hY : ∀ t, (C t).footprintWidth 1 + (C t).collarWidth 0 ≤ (C t).carrierWidth 1)
    (hZ : ∀ t, (C t).footprintWidth 2 + (C t).collarWidth 1 ≤ (C t).carrierWidth 2) :
    let K := Cut S level len start top
    let U := ↥(startingCollarSlots S level len start top)
    let owner : K ⊕ U → K := Sum.elim id (fun t => slotCut S level len start top t.val)
    let piece : K ⊕ U → Finset (Site 3) :=
      Sum.elim (fun z => (groups S level len start top z).biUnion
        (slotTrimmedInput S level len start top F carrier C)) (fun t => (C t).directInput)
    ∀ z, (Finset.univ.filter fun p => owner p = z).biUnion piece =
       cohortPrefixBase S level len start top F carrier z := by
  classical
  intro K U owner piece z
  have owner_iff (t : U) : owner (.inr t) = z ↔ t.val ∈ groups S level len start top z := by
    rw [mem_groups]
    exact ⟨fun h => congrArg Subtype.val h, fun h => Subtype.ext h⟩
  have hSplit (t : U) : (C t).directInput ∪ (C t).remainingG =
      slotRawInput S level len start top F carrier t.val :=
    ((C t).directInput_union_remainingG (hY t) (hZ t)).trans (hRead t)
  ext x
  change (x ∈ (Finset.univ.filter fun p => owner p = z).biUnion piece) ↔
    x ∈ (groups S level len start top z).biUnion (slotRawInput S level len start top F carrier)
  simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨p | t, hp, hx⟩
    · change p = z at hp
      subst p
      obtain ⟨u, hu, hxu⟩ := Finset.mem_biUnion.mp hx
      refine ⟨u, hu, ?_⟩
      by_cases h : u ∈ startingCollarSlots S level len start top
      · simp only [slotTrimmedInput, dif_pos h] at hxu
        rw [← hSplit ⟨u, h⟩]
        exact Finset.mem_union_right _ hxu
      · simpa only [slotTrimmedInput, dif_neg h] using hxu
    · exact ⟨t.val, (owner_iff t).mp hp, hSplit t ▸ Finset.mem_union_left _ hx⟩
  · rintro ⟨t, ht, hx⟩
    by_cases h : t ∈ startingCollarSlots S level len start top
    · let u : U := ⟨t, h⟩
      have hxu : x ∈ (C u).directInput ∪ (C u).remainingG := (hSplit u).symm ▸ hx
      rcases Finset.mem_union.mp hxu with hd | hr
      · exact ⟨.inr u, (owner_iff u).mpr ht, hd⟩
      · exact ⟨.inl z, rfl, Finset.mem_biUnion.mpr ⟨t, ht, by simpa only [slotTrimmedInput, dif_pos h] using hr⟩⟩
    · exact ⟨.inl z, rfl, Finset.mem_biUnion.mpr ⟨t, ht, by simpa only [slotTrimmedInput, dif_neg h] using hx⟩⟩

end ContinuousRectangleTilings.LiteralCohortTags
