import Theorems.RectangleTilingsActualCohortOutputPattern
import Theorems.RectangleTilingsTrimmedCohortArrays
import Theorems.RectangleTilingsNativeEventCarrierReadback

/-! Choose the actual arrays in the assigned room and retain them across the literal starting trim. -/
set_option autoImplicit false
set_option maxHeartbeats 6100000
set_option maxRecDepth 16500
noncomputable section

namespace ContinuousRectangleTilings.LiteralCohortTags

open ProjectedArray

/-- A positive-length physical hole cannot both start and end at
one cut. Its actual carrier key appears at most once in that cohort. -/
theorem group_slot_owner_injective {ι : Type}
    (S : Finset ι) (level : ι → ℤ) (len : ι → ℕ) (start top : ℤ)
    (z : Cut S level len start top) :
    Function.Injective fun t : ↥(groups S level len start top z) => t.val.val.1 := by
  rintro ⟨⟨⟨p, b⟩, hp⟩, hz⟩ ⟨⟨⟨q, c⟩, hq⟩, hz'⟩ he
  change p = q at he
  subst q
  have hl := (mem_tags.mp hp).2.1
  change 0 < len p at hl
  have hL := (mem_groups S level len start top).mp hz
  have hR := (mem_groups S level len start top).mp hz'
  cases b <;> cases c <;> simp only [height, Bool.false_eq_true, if_true, if_false] at hL hR
  · rfl
  · omega
  · omega
  · rfl

theorem group_slot_raw_trimmed_pairwise {ι : Type}
    (S : Finset ι) (level : ι → ℤ) (len : ι → ℕ) (start top : ℤ)
    (z : Cut S level len start top) (F carrier : ι → Finset (Site 3))
    (C : ↥(startingCollarSlots S level len start top) → StartingColumnCollar)
    (hF : ∀ p ∈ S, F p ⊆ carrier p) (hApart : (S : Set ι).PairwiseDisjoint carrier)
    (hRead : ∀ t, (C t).original.gTerminal = slotRawInput S level len start top F carrier t.val)
    (hY : ∀ t, (C t).footprintWidth 1 + (C t).collarWidth 0 ≤ (C t).carrierWidth 1)
    (hZ : ∀ t, (C t).footprintWidth 2 + (C t).collarWidth 1 ≤ (C t).carrierWidth 2) :
    let group := groups S level len start top z
    let raw := slotRawInput S level len start top F carrier
    let trimmed := slotTrimmedInput S level len start top F carrier C
    (group : Set _).PairwiseDisjoint raw ∧ (group : Set _).PairwiseDisjoint trimmed := by
  classical
  intro group raw trimmed
  have hRaw (t : Slot S level len start top) : raw t ⊆ carrier t.val.1 := by
    unfold raw slotRawInput
    split
    · exact hF _ (mem_tags.mp t.property).1
    · exact Finset.sdiff_subset
  have hTrim (t : Slot S level len start top) : trimmed t ⊆ raw t := by
    by_cases hh : t ∈ startingCollarSlots S level len start top
    · let i : ↥(startingCollarSlots S level len start top) := ⟨t, hh⟩
      change (if _h : t ∈ startingCollarSlots S level len start top then (C ⟨t, _h⟩).remainingG else raw t) ⊆ raw t
      rw [dif_pos hh]
      change (C i).remainingG ⊆ slotRawInput S level len start top F carrier i.val
      rw [← hRead i, ← (C i).directInput_union_remainingG (hY i) (hZ i)]
      exact Finset.subset_union_right
    · simp [trimmed, slotTrimmedInput, raw, hh]
  have hr : (group : Set _).PairwiseDisjoint raw := by
    intro t ht u hu hne
    apply (hApart (mem_tags.mp t.property).1 (mem_tags.mp u.property).1 ?_).mono (hRaw t) (hRaw u)
    intro he
    exact hne (congrArg Subtype.val (group_slot_owner_injective S level len start top z
      (show (⟨t, ht⟩ : ↥group).val.val.1 = (⟨u, hu⟩ : ↥group).val.val.1 from he)))
  exact ⟨hr, fun _ ht _ hu hne => (hr ht hu hne).mono (hTrim _) (hTrim _)⟩

/-- Select the physical output arrays inside the fixed actual cap room
from the raw input's charge. The upper auxiliary solver receives the
trimmed pattern with every chosen array unchanged. -/
theorem TwoAxisCondition.exists_uniform_refinedCohortArrayPattern_four {P : Finset (Box 4)}
    (hP : TwoAxisCondition P) (M : ℕ+) (movie : Fin 4)
    (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)) (maxPorts : ℕ) :
    ∃ K : ℕ, ∀ {ι : Type} (S : Finset ι), S.card ≤ maxPorts →
      ∀ (A : ι → OpenCornerArenas) (level : ι → ℤ) (len : ι → ℕ) (start top : ℤ)
        (z : Cut S level len start top),
      (∀ p ∈ S, (A p).Partitions) → (S : Set ι).PairwiseDisjoint (fun p => (A p).carrier.finsetCells) →
      ∀ (C : ↥(startingCollarSlots S level len start top) → StartingColumnCollar)
        (core : Finset (Site 3)) (width scale gap : ℕ) (O : HalfOpenLatticeBox 3),
      let F (p : ι) := (A p).footprint.finsetCells
      let carrier (p : ι) := (A p).carrier.finsetCells
      let group := groups S level len start top z
      let raw := slotRawInput S level len start top F carrier
      let trim := slotTrimmedInput S level len start top F carrier C
      (∀ t, (C t).original.gTerminal = raw t.val) →
      (∀ t k, (M : ℕ) ∣ (C t).collarWidth k) →
      (∀ t, (C t).footprintWidth 1 + (C t).collarWidth 0 ≤ (C t).carrierWidth 1) →
      (∀ t, (C t).footprintWidth 2 + (C t).collarWidth 1 ≤ (C t).carrierWidth 2) →
      finiteRegionCharge (deleteAxisPalette P movie) (group.biUnion raw) = 0 →
      CohortCoreCover M width core → Disjoint (group.biUnion raw) core → O.finsetCells ⊆ core →
      Nat.ModEq (M : ℕ) scale 1 →
      (∀ j, (footprintPackingWidth (M : ℕ) scale gap K : ℤ) ≤ O.upper j - O.lower j) →
      Nonempty (PhysicalCohortArrayPattern P M movie (group.biUnion trim) O scale gap (z.val - start).toNat K) := by
  classical
  obtain ⟨K, build⟩ := hP.exists_uniform_actualCohortOutputPattern_four M movie hM maxPorts
  refine ⟨K, ?_⟩
  intro ι S hCount A level len start top z hPart hApart C core width scale gap O
    F carrier group raw trim hRead hP hY hZ hRaw hCover hCore hRoom hPhase hSize
  obtain ⟨R⟩ := build S hCount A level len start top z hPart hApart hRaw
    core width scale gap O hCover hCore hRoom hPhase hSize
  have hF (p : ι) (hp : p ∈ S) : F p ⊆ carrier p := (hPart p hp).footprint_inCarrier
  obtain ⟨hR, hT⟩ := group_slot_raw_trimmed_pairwise S level len start top z F carrier C hF hApart hRead hY hZ
  refine ⟨R.trimStartingCollars group raw trim hR hT ?_⟩
  intro t _
  by_cases ht : t ∈ startingCollarSlots S level len start top
  · let i : ↥(startingCollarSlots S level len start top) := ⟨t, ht⟩
    exact Or.inr ⟨C i, (hRead i).symm, by simp [trim, slotTrimmedInput, ht, i],
      hP i, hY i, hZ i⟩
  · exact Or.inl (by simp [trim, slotTrimmedInput, ht, raw])

end ContinuousRectangleTilings.LiteralCohortTags
