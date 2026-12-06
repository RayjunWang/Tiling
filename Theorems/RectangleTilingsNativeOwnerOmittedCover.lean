import Theorems.RectangleTilingsStartingCohortGuardClosure
import Theorems.RectangleTilingsStartingNativePartition
import Theorems.RectangleTilingsNativeEventCarrierReadback

/-! The selected native omissions have exactly the physical terminal, path and inserted collar ledger. -/
set_option autoImplicit false
set_option maxHeartbeats 3200000
noncomputable section

namespace ContinuousRectangleTilings

theorem StartingColumnCollar.terminal_and_directCore_eq (C : StartingColumnCollar)
    (hY : C.footprintWidth 1 + C.collarWidth 0 ≤ C.carrierWidth 1)
    (hZ : C.footprintWidth 2 + C.collarWidth 1 ≤ C.carrierWidth 2) :
    (C.original.footprint.finsetCells ∪ C.directBase) ∪ C.remainingG =
      (C.original.footprint.finsetCells ∪ C.original.gTerminal) ∪ C.directCore := by
  rw [Finset.union_assoc, ← C.gTerminal_union_directCore hY hZ, ← Finset.union_assoc]

namespace LiteralCohortTags

/-- Fold the original owner-indexed omissions over the whole actual
band. Exact source tags produce every path once at its own native node. -/
theorem nativeOwnerOmitted_cover {ι : Type}
    (S : Finset ι) (level : ι → ℤ) (len : ι → ℕ) (start top : ℤ)
    (anchor : ι → Site 3) (side : ι → Fin 3 → Bool) (f L : ι → Fin 3 → ℕ)
    (omitted : ↥S → Finset (Site 3)) (path : Slot S level len start top → Finset (Site 3))
    (C : ↥(startingCollarSlots S level len start top) → StartingColumnCollar) :
    let D := ↥(startingCollarSlots S level len start top)
    let own := eventOwner S level len start top
    let mode := eventMode S level len start top
    let shape (p : ι) := openCornerArenas (anchor p) (side p) (f p) (L p)
    let terminal (p : ι) := (mode p).nativeTerminals (anchor p) (side p) (f p) (L p)
    (∀ v, mode v.val ≠ .startingParked → omitted v =
      terminal v.val ∪ (nativeNodeSlots S level len start top v).biUnion path) →
    (∀ (d : D), let v := own d.val
      omitted v = ((C d).original.footprint.finsetCells ∪ (C d).directBase ∪ (C d).remainingG) ∪ path d.val) →
    (∀ (d : D), (C d).original = shape (own d.val).val) →
    (∀ (d : D), (C d).footprintWidth 1 + (C d).collarWidth 0 ≤ (C d).carrierWidth 1) →
    (∀ (d : D), (C d).footprintWidth 2 + (C d).collarWidth 1 ≤ (C d).carrierWidth 2) →
    Finset.univ.biUnion omitted =
      (S.biUnion terminal ∪ Finset.univ.biUnion path) ∪ Finset.univ.biUnion (fun d : D => (C d).directCore) := by
  classical
  intro D own mode shape terminal hOrdinary hStarting hCar hY hZ
  let direct (v : ↥S) := (Finset.univ.filter fun d : D => own d.val = v).biUnion fun d => (C d).directCore
  have atOwner (v : ↥S) :
      omitted v = (terminal v.val ∪ (nativeNodeSlots S level len start top v).biUnion path) ∪ direct v := by
    by_cases hv : mode v.val = .startingParked
    · obtain ⟨d, hd, _⟩ := existsUnique_startingCollarSlot_of_owner S level len start top v hv
      change own d.val = v at hd
      subst v
      have hSlots : nativeNodeSlots S level len start top (own d.val) = {d.val} := by
        ext t
        rw [mem_nativeNodeSlots, Finset.mem_singleton]
        exact ⟨startingSlot_of_same_owner S level len start top d t, fun e => e ▸ rfl⟩
      have hdirect : direct (own d.val) = (C d).directCore := by
        have hD : Finset.univ.filter (fun t : D => own t.val = own d.val) = {d} := by
          ext t
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
          exact ⟨fun h => Subtype.ext (startingSlot_of_same_owner S level len start top d t.val h),
            fun e => e ▸ rfl⟩
        simp [direct, hD]
      have hTerm : terminal (own d.val).val = (C d).original.footprint.finsetCells ∪ (C d).original.gTerminal := by
        rw [hCar d]
        simp [terminal, hv, OpenCornerExteriorMode.nativeTerminals, shape]
      rw [hStarting d, hSlots, Finset.singleton_biUnion, hdirect, hTerm,
        (C d).terminal_and_directCore_eq (hY d) (hZ d)]
      ac_rfl
    · have hdirect : direct v = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro x hx
        obtain ⟨d, hd, _⟩ := Finset.mem_biUnion.mp hx
        have hEq := (Finset.mem_filter.mp hd).2
        apply hv
        rw [← hEq]
        exact ((mem_startingCollarSlots S level len start top).mp d.property).2
      simp [hOrdinary v hv, hdirect]
  ext x
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_union, atOwner]
  constructor
  · rintro ⟨v, (hx | hx) | hx⟩
    · exact Or.inl (Or.inl ⟨v.val, v.property, hx⟩)
    · obtain ⟨t, _, ht⟩ := hx
      exact Or.inl (Or.inr ⟨t, ht⟩)
    · obtain ⟨d, _, hd⟩ := Finset.mem_biUnion.mp hx
      exact Or.inr ⟨d, hd⟩
  · rintro ((⟨p, hp, hx⟩ | ⟨t, ht⟩) | ⟨d, hd⟩)
    · exact ⟨⟨p, hp⟩, Or.inl (Or.inl hx)⟩
    · exact ⟨own t, Or.inl (Or.inr ⟨t, (mem_nativeNodeSlots S level len start top).mpr rfl, ht⟩)⟩
    · exact ⟨own d.val, Or.inr (Finset.mem_biUnion.mpr
        ⟨d, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, hd⟩)⟩

end LiteralCohortTags

end ContinuousRectangleTilings

