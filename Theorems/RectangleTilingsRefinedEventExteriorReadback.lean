import Theorems.RectangleTilingsStartingCutPartition
import Theorems.RectangleTilingsNativeTerminalsEventLedger

/-! The solved native projected exterior is the exact exterior of the refined event compiler. -/
set_option autoImplicit false
set_option maxHeartbeats 4000000
noncomputable section

namespace ContinuousRectangleTilings.LiteralCohortTags

/-- Read back a common exterior after splitting off independently
positive starting collars. Their direct core belongs to the geometric
reserve ledger, including when it is absent from the ordinary comb. -/
theorem refinedNativeExterior_eq_compilerExterior {ι : Type}
    (S : Finset ι) (start : ℤ) (H : ℕ) (level : ι → ℤ) (len : ι → ℕ)
    (anchor : ι → Site 3) (side : ι → Fin 3 → Bool) (f L : ι → Fin 3 → ℕ)
    (base stationary late : Finset (Site 3)) (path : ι → Finset (Site 3))
    (hMeet : ∀ p ∈ S, 0 < len p ∧ level p < start + (H : ℤ) ∧ start < level p + (len p : ℤ))
    (hSize : ∀ p ∈ S, ∀ j, f p j ≤ L p j) :
    let top := start + (H : ℤ)
    let A (p : ι) := openCornerArenas (anchor p) (side p) (f p) (L p)
    let F (p : ι) := (A p).footprint.finsetCells
    let carrier (p : ι) := (A p).carrier.finsetCells
    let terminal (p : ι) := (eventMode S level len start top p).nativeTerminals (anchor p) (side p) (f p) (L p)
    let T := Cut S level len start top
    let D := ↥(startingCollarSlots S level len start top)
    let removed := S.biUnion fun p => terminal p ∪ path p
    let parked := (parkedBandPorts S start H level len).biUnion F ∪ stationary
    ∀ (C : D → StartingColumnCollar) (core : T → Finset (Site 3)),
      let input (z : T) := (groups S level len start top z).biUnion
        (slotTrimmedInput S level len start top F carrier C)
      let arena (z : T) := input z ∪ core z
      let direct (t : D) := (C t).directBase
      let directCore := Finset.univ.biUnion fun t => (C t).directCore
      (∀ t, (C t).original.gTerminal = slotRawInput S level len start top F carrier t.val) →
      (∀ t, (C t).footprintWidth 1 + (C t).collarWidth 0 ≤ (C t).carrierWidth 1) →
      (∀ t, (C t).footprintWidth 2 + (C t).collarWidth 1 ≤ (C t).carrierWidth 2) →
      Finset.univ.biUnion core = (S.biUnion path) ∪ late →
      base \ (((stationary ∪ late) ∪ removed) ∪ directCore) =
        (base \ parked) \ Finset.univ.biUnion (Sum.elim arena direct) := by
  classical
  intro top A F carrier terminal T D removed parked C core input arena direct directCore hC hy hz hCore
  let owner : T ⊕ D → T := Sum.elim id (fun t => slotCut S level len start top t.val)
  let piece : T ⊕ D → Finset (Site 3) := Sum.elim input (fun t => (C t).directInput)
  have hPrefix (z : T) :
      (Finset.univ.filter fun p => owner p = z).biUnion piece = cohortPrefixBase S level len start top F carrier z :=
    refined_startingCut_prefix_eq S level len start top F carrier C hC hy hz z
  have hPiece : Finset.univ.biUnion piece =
      (Finset.univ : Finset T).biUnion (cohortPrefixBase S level len start top F carrier) := by
    ext x
    constructor
    · intro hx
      obtain ⟨p, _, hp⟩ := Finset.mem_biUnion.mp hx
      refine Finset.mem_biUnion.mpr ⟨owner p, Finset.mem_univ _, ?_⟩
      rw [← hPrefix (owner p)]
      exact Finset.mem_biUnion.mpr ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, hp⟩
    · intro hx
      obtain ⟨z, _, hz⟩ := Finset.mem_biUnion.mp hx
      rw [← hPrefix z] at hz
      obtain ⟨p, _, hp⟩ := Finset.mem_biUnion.mp hz
      exact Finset.mem_biUnion.mpr ⟨p, Finset.mem_univ _, hp⟩
  have hDirect (t : D) : direct t = (C t).directInput ∪ (C t).directCore := by
    exact (Finset.sdiff_union_of_subset (C t).directCore_subset).symm
  have hArenas :
      Finset.univ.biUnion (Sum.elim arena direct) =
        (Finset.univ.biUnion piece ∪ Finset.univ.biUnion core) ∪ directCore := by
    ext x
    constructor
    · intro hx
      obtain ⟨z | t, _, hp⟩ := Finset.mem_biUnion.mp hx
      · change x ∈ input z ∪ core z at hp
        rcases Finset.mem_union.mp hp with h | h
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨Sum.inl z, Finset.mem_univ _, h⟩))
        · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨z, Finset.mem_univ _, h⟩))
      · change x ∈ direct t at hp
        rw [hDirect] at hp
        rcases Finset.mem_union.mp hp with h | h
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨Sum.inr t, Finset.mem_univ _, h⟩))
        · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨t, Finset.mem_univ _, h⟩)
    · intro hx
      rcases Finset.mem_union.mp hx with h | h
      · rcases Finset.mem_union.mp h with hp | hc
        · obtain ⟨z | t, _, h⟩ := Finset.mem_biUnion.mp hp
          · exact Finset.mem_biUnion.mpr ⟨Sum.inl z, Finset.mem_univ _, Finset.mem_union_left _ h⟩
          · refine Finset.mem_biUnion.mpr ⟨Sum.inr t, Finset.mem_univ _, ?_⟩
            change x ∈ direct t
            rw [hDirect]
            exact Finset.mem_union_left _ h
        · obtain ⟨z, _, h⟩ := Finset.mem_biUnion.mp hc
          exact Finset.mem_biUnion.mpr ⟨Sum.inl z, Finset.mem_univ _, Finset.mem_union_right _ h⟩
      · obtain ⟨t, _, h⟩ := Finset.mem_biUnion.mp h
        refine Finset.mem_biUnion.mpr ⟨Sum.inr t, Finset.mem_univ _, ?_⟩
        change x ∈ direct t
        rw [hDirect]
        exact Finset.mem_union_right _ h
  have hRemoved : removed = S.biUnion terminal ∪ S.biUnion path := by
    ext x
    simp only [removed, Finset.mem_biUnion, Finset.mem_union]
    constructor
    · rintro ⟨p, hp, hx | hx⟩
      · exact Or.inl ⟨p, hp, hx⟩
      · exact Or.inr ⟨p, hp, hx⟩
    · rintro (⟨p, hp, hx⟩ | ⟨p, hp, hx⟩)
      · exact ⟨p, hp, Or.inl hx⟩
      · exact ⟨p, hp, Or.inr hx⟩
  rw [hArenas, hPiece, hCore, hRemoved]
  have hTerminal : S.biUnion terminal =
      (parkedBandPorts S start H level len).biUnion F ∪
        (Finset.univ : Finset T).biUnion (cohortPrefixBase S level len start top F carrier) :=
    nativeTerminals_eq_parked_and_prefixes S start H level len anchor side f L hMeet hSize
  rw [hTerminal]
  ext x
  simp only [parked, Finset.mem_sdiff, Finset.mem_union]
  tauto

end ContinuousRectangleTilings.LiteralCohortTags
