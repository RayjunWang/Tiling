import Theorems.RectangleTilingsActualEventOmissions
import Theorems.RectangleTilingsRefinedEventComplementCharge

/-! The positive projected solution applies to the exact original event residual. -/
set_option autoImplicit false
set_option maxHeartbeats 5200000
noncomputable section

namespace ContinuousRectangleTilings.LiteralCohortTags

theorem actualEventResidual_eq_compilerResidual {ι : Type}
    (S : Finset ι) (start : ℤ) (H : ℕ) (level : ι → ℤ) (len : ι → ℕ)
    (anchor : ι → Site 3) (side : ι → Fin 3 → Bool) (f L : ι → Fin 3 → ℕ)
    (base stationary late : Finset (Site 3))
    (hMeet : ∀ p ∈ S, 0 < len p ∧ level p < start + (H : ℤ) ∧ start < level p + (len p : ℤ))
    (hSize : ∀ p ∈ S, ∀ j, f p j ≤ L p j) :
    let top := start + (H : ℤ)
    let A (p : ι) := openCornerArenas (anchor p) (side p) (f p) (L p)
    let F (p : ι) := (A p).footprint.finsetCells
    let carrier (p : ι) := (A p).carrier.finsetCells
    let terminal (p : ι) := (eventMode S level len start top p).nativeTerminals (anchor p) (side p) (f p) (L p)
    let T := Cut S level len start top
    let D := ↥(startingCollarSlots S level len start top)
    let parked := (parkedBandPorts S start H level len).biUnion F ∪ stationary
    ∀ (C : D → StartingColumnCollar) (core : T → Finset (Site 3))
      (path : Slot S level len start top → Finset (Site 3)) (omitted : ↥S → Finset (Site 3)),
      let input (z : T) := (groups S level len start top z).biUnion
        (slotTrimmedInput S level len start top F carrier C)
      let arena (z : T) := input z ∪ core z
      let direct (t : D) := (C t).directBase
      let directCore := Finset.univ.biUnion fun t => (C t).directCore
      (∀ t, (C t).original.gTerminal = slotRawInput S level len start top F carrier t.val) →
      (∀ t, (C t).footprintWidth 1 + (C t).collarWidth 0 ≤ (C t).carrierWidth 1) →
      (∀ t, (C t).footprintWidth 2 + (C t).collarWidth 1 ≤ (C t).carrierWidth 2) →
      Finset.univ.biUnion core = (Finset.univ.biUnion path) ∪ late →
      Finset.univ.biUnion omitted = ((S.biUnion terminal) ∪ Finset.univ.biUnion path) ∪ directCore →
      base \ ((stationary ∪ late) ∪ Finset.univ.biUnion omitted) =
        (base \ parked) \ Finset.univ.biUnion (Sum.elim arena direct) := by
  classical
  intro top A F carrier terminal T D parked C core path omitted input arena direct directCore hC hY hZ hCore hOmit
  let pathAt (p : ι) := (Finset.univ.filter fun t : Slot S level len start top => port S level len start top t = p).biUnion path
  have hByOwner : S.biUnion pathAt = Finset.univ.biUnion path := actualOwnerNativePath_cover path
  have hCore' : Finset.univ.biUnion core = (S.biUnion pathAt) ∪ late := hCore.trans (congrArg (· ∪ late) hByOwner.symm)
  have h := refinedNativeExterior_eq_compilerExterior S start H level len anchor side f L base stationary late
    pathAt hMeet hSize C core hC hY hZ hCore'
  have hReassociate :
      (S.biUnion fun p => terminal p ∪ pathAt p) = (S.biUnion terminal) ∪ S.biUnion pathAt := by
    ext x
    simp only [Finset.mem_biUnion, Finset.mem_union]
    constructor
    · rintro ⟨p, hp, ht | ht⟩
      · exact Or.inl ⟨p, hp, ht⟩
      · exact Or.inr ⟨p, hp, ht⟩
    · rintro (⟨p, hp, hx⟩ | ⟨p, hp, hx⟩)
      · exact ⟨p, hp, Or.inl hx⟩
      · exact ⟨p, hp, Or.inr hx⟩
  change base \ (((stationary ∪ late) ∪ (S.biUnion fun p => terminal p ∪ pathAt p)) ∪ directCore) =
    (base \ parked) \ Finset.univ.biUnion (Sum.elim arena direct) at h
  rw [hReassociate, hByOwner] at h
  rw [hOmit]
  simpa only [Finset.union_assoc] using h

end ContinuousRectangleTilings.LiteralCohortTags

