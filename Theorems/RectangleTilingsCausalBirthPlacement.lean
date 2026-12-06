import Theorems.RectangleTilingsCausalOrdinaryArrayState
import Theorems.RectangleTilingsHeldArrayRegistryGeometry
import Theorems.RectangleTilingsScheduledEventEndpointRooms

/-! Recover the exact endpoint tag from the slot that actually emitted each
array carrier, then read the reflected phase for the right-hand placement. -/
set_option autoImplicit false
set_option maxHeartbeats 7200000
noncomputable section

namespace ContinuousRectangleTilings.ProjectedArray.CausalHoldingRoomCatalogue

open LiteralCohortTags
open scoped Classical

variable {P : Finset (Box 4)} {movie : Fin 4} {scale : ℕ} {M : ℕ+} {events mesh gap : ℕ}
  {room : MovieEndpointTag M events → HalfOpenLatticeBox 3} {born : ArrayBoundary P movie scale}

theorem exists_birthPlacement (H : CausalHoldingRoomCatalogue room mesh gap born)
    (event : Fin events) (reverse : Bool) (birth : EventInterval) (cut : H.Slot → ℤ)
    (hTag : ∀ z, H.owner z = scheduledEventEndpointTag M event reverse birth.lower birth.width (cut z))
    (hHeight : ∀ z p, p ∈ (H.template z).carriers → born.height p = (cut z - birth.lower).toNat)
    {base : Finset (Site 3)} (hFit : born.Fits base birth.width) (hPeriod : (M : ℕ) ∣ birth.width) :
    let A := if reverse then born.waitingDual M else born
    ∃ X : EndpointArrayPlacement room reverse gap A, ∀ p ∈ A.carriers, (X.tag p).1 = some event := by
  intro A
  let original := if reverse then born.reflectHeight birth.width else born
  have hKeys : original.carriers = born.carriers := by cases reverse <;> rfl
  have hFoot (p : ArrayCarrier P) :
      arrayFootprint movie (original.atom p) scale = arrayFootprint movie (born.atom p) scale := by
    cases reverse <;> rfl
  have hSelection (p : ArrayCarrier P) (hp : p ∈ original.carriers) :
      ∃ z : H.Slot, p ∈ (H.template z).carriers := by
    rw [hKeys, H.covers] at hp
    obtain ⟨z, _, hz⟩ := Finset.mem_biUnion.mp hp
    exact ⟨z, hz⟩
  let tag (p : ArrayCarrier P) :=
    if hp : p ∈ original.carriers then H.owner (hSelection p hp).choose
    else scheduledEventEndpointTag M event reverse birth.lower birth.width birth.lower
  have hOrigin (p : ArrayCarrier P) (hp : p ∈ original.carriers) : (tag p).1 = some event := by
    simp only [tag, dif_pos hp, hTag, scheduledEventEndpointTag]
  have hSide (p : ArrayCarrier P) (hp : p ∈ original.carriers) : (tag p).2.1 = reverse := by
    simp only [tag, dif_pos hp, hTag, scheduledEventEndpointTag]
  have hPhase (p : ArrayCarrier P) (hp : p ∈ original.carriers) : (tag p).2.2.val = original.height p % (M : ℕ) := by
    let z := (hSelection p hp).choose
    have hz : p ∈ (H.template z).carriers := (hSelection p hp).choose_spec
    have he : tag p = scheduledEventEndpointTag M event reverse birth.lower birth.width (cut z) := by
      simp only [tag, dif_pos hp, hTag, z]
    rw [he]
    change (if reverse then birth.width - (cut z - birth.lower).toNat else (cut z - birth.lower).toNat) %
      (M : ℕ) = original.height p % (M : ℕ)
    rw [← hHeight z p hz]
    cases reverse <;> rfl
  have hNest (p : ArrayCarrier P) (hp : p ∈ original.carriers) :
      (arrayFootprint movie (original.atom p) scale).IsNestedIn (room (tag p)) := by
    let z := (hSelection p hp).choose
    have hz : p ∈ (H.template z).carriers := (hSelection p hp).choose_spec
    have he : tag p = H.owner z := dif_pos hp
    rw [hFoot p, he]
    intro j
    have hc := H.clear z p hz j
    have hn := H.nested z j
    have hnn := Int.natCast_nonneg gap
    change (H.room z).lower j + (gap : ℤ) ≤ (arrayFootprint movie (born.atom p) scale).lower j ∧
      (arrayFootprint movie (born.atom p) scale).upper j + (gap : ℤ) ≤ (H.room z).upper j at hc
    exact ⟨by have hL := hc.1; have hR := hn.1; omega, arrayFootprint_ordered movie (born.atom p) scale j,
      by have hL := hc.2; have hR := hn.2.2; omega⟩
  let X : EndpointArrayPlacement room reverse gap original :=
    ⟨tag, hSide, hPhase, hNest, fun p hp q hq hne _ => by
      rw [hFoot p, hFoot q]
      exact H.carrier_pairwise (hKeys ▸ hp) (hKeys ▸ hq) hne⟩
  have hDual : original.PhaseMatched M A := by
    cases reverse
    · exact ⟨rfl, fun _ _ => Nat.ModEq.refl _⟩
    · exact ArrayBoundary.PhaseMatched.reflect_periodic_to_waitingDual M
        (show born.PhaseMatched M born from ⟨rfl, fun _ _ => Nat.ModEq.refl _⟩) hFit hPeriod
  exact ⟨X.transfer hDual, fun p hp => hOrigin p (hDual.1.symm ▸ hp)⟩

end ContinuousRectangleTilings.ProjectedArray.CausalHoldingRoomCatalogue
