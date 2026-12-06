import Theorems.RectangleTilingsActualForwardEventChronology
import Theorems.RectangleTilingsActualBackwardEventChronology
import Theorems.RectangleTilingsActualProtectedRunBatches

/-! The chronological cells with actual event tags partition the real
run channels into their two sides. -/
set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

open scoped Classical

theorem LiteralMovieChronology.biUnion_optional_tag {α β : Type} [Fintype α]
    {start finish : ℤ} {M : ℕ+} (C : LiteralMovieChronology start finish M)
    (tag : ℕ → Option α) (hTag : ∀ a, ∃ k < C.count, tag k = some a) (owner : α → Finset β) :
    (Finset.univ : Finset (Fin C.count)).biUnion (fun k => (tag k.val).elim ∅ owner) =
      Finset.univ.biUnion owner := by
  ext x
  constructor
  · intro h
    obtain ⟨k, _, hk⟩ := Finset.mem_biUnion.mp h
    cases he : tag k.val with
    | none => simp [he] at hk
    | some a => exact Finset.mem_biUnion.mpr ⟨a, Finset.mem_univ _, by simpa only [he, Option.elim_some] using hk⟩
  · intro h
    obtain ⟨a, _, ha⟩ := Finset.mem_biUnion.mp h
    obtain ⟨k, hk, he⟩ := hTag a
    exact Finset.mem_biUnion.mpr ⟨⟨k, hk⟩, Finset.mem_univ _, by simpa only [he, Option.elim_some] using ha⟩

namespace ScheduledDirectionalMovie

variable {ι : Type} [DecidableEq ι] {P : Finset (Box 4)} {A : HalfOpenLatticeBox 4}
  {I : Finset ι} {B : ι → HalfOpenLatticeBox 4} {movie : Fin 4} {M : ℕ+}
  {kind : ι → DirectionalHoleKind movie} {bottom top length gap countBound maxWidth expansion a K : ℕ}
  {S : ScheduledDirectionalMovie P A I B movie M kind bottom top length gap countBound maxWidth expansion a K}

theorem ForwardEventChronology.channelOwner_union {β : Type} (F : S.ForwardEventChronology)
    (owner : ↥S.forwardEvents → Finset β) :
    (Finset.univ : Finset (Fin F.timeline.count)).biUnion (fun k => (F.tag k.val).elim ∅ owner) =
      Finset.univ.biUnion owner :=
  F.timeline.biUnion_optional_tag F.tag F.original_cells owner

theorem BackwardEventChronology.channelOwner_union {β : Type} (F : S.BackwardEventChronology)
    (owner : ↥S.backwardEvents → Finset β) :
    (Finset.univ : Finset (Fin F.timeline.count)).biUnion (fun k => (F.tag k.val).elim ∅ owner) =
      Finset.univ.biUnion owner :=
  F.timeline.biUnion_optional_tag F.tag F.original_cells owner

theorem protectedRunSourceRegions_side_cover
    {newExpansion newA newK buffer : ℕ} (direction : Finset (PhysicalMovieEvent ι) → Bool)
    (Q : ∀ r : PhysicalRunIndex I kind,
      ProtectedRunSource P A (B r.val) movie (physicalRunAxis r).val M bottom top newExpansion newA newK buffer
        (S.band (S.assign r)) (direction (S.assign r)))
    (W : ScheduledMovieRealization S) (hPorts : ∀ r, (W.packet r).ports = (Q r).packet.ports) :
    ((Finset.univ : Finset ↥S.forwardEvents).biUnion fun c => S.protectedRunSourceRegion direction Q c.val) ∪
      ((Finset.univ : Finset ↥S.backwardEvents).biUnion fun c => S.protectedRunSourceRegion direction Q c.val) =
      W.runChannels := by
  ext x
  change x ∈ _ ↔ x ∈ (physicalRunInventory I kind).biUnion (fun r => (W.packet r).ports)
  constructor
  · intro h
    rcases Finset.mem_union.mp h with h | h
    all_goals
      obtain ⟨c, _, hc⟩ := Finset.mem_biUnion.mp h
      obtain ⟨r, hr, hx⟩ := Finset.mem_biUnion.mp hc
      exact Finset.mem_biUnion.mpr ⟨r, (Finset.mem_filter.mp hr).1, (hPorts r).symm ▸ hx⟩
  · intro h
    obtain ⟨r, hr, hx⟩ := Finset.mem_biUnion.mp h
    have hOwner : S.assign r ∈ S.clusters := by
      rw [← S.order_cover]
      exact List.mem_toFinset.mpr (S.assigned r)
    have hSource : x ∈ S.protectedRunSourceRegion direction Q (S.assign r) :=
      Finset.mem_biUnion.mpr ⟨r, Finset.mem_filter.mpr ⟨hr, rfl⟩, hPorts r ▸ hx⟩
    cases he : S.towardCollector (S.assign r)
    · let b : ↥S.backwardEvents := ⟨S.assign r, Finset.mem_filter.mpr ⟨hOwner, he⟩⟩
      exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨b, Finset.mem_univ _, hSource⟩)
    · let b : ↥S.forwardEvents := ⟨S.assign r, Finset.mem_filter.mpr ⟨hOwner, he⟩⟩
      exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨b, Finset.mem_univ _, hSource⟩)

end ScheduledDirectionalMovie
end ContinuousRectangleTilings
