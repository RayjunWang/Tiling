import Theorems.RectangleTilingsSharedMovieEndpointCarrierGuards
import Theorems.RectangleTilingsRightEdgeStageSources

/-! Assemble and retain the actual endpoint room of every emitted source array. -/
set_option autoImplicit false
set_option maxHeartbeats 6000000
noncomputable section

namespace ContinuousRectangleTilings.ProjectedArray

open scoped Classical

structure EndpointArrayPlacement {P : Finset (Box 4)} {movie : Fin 4} {scale : ℕ}
    {M : ℕ+} {events : ℕ} (room : MovieEndpointTag M events → HalfOpenLatticeBox 3)
    (reverse : Bool) (gap : ℕ) (A : ArrayBoundary P movie scale) where
  tag : ArrayCarrier P → MovieEndpointTag M events
  side : ∀ p ∈ A.carriers, (tag p).2.1 = reverse
  residue : ∀ p ∈ A.carriers, (tag p).2.2.val = A.height p % (M : ℕ)
  nested : ∀ p ∈ A.carriers, (arrayFootprint movie (A.atom p) scale).IsNestedIn (room (tag p))
  sameRoomSeparated : (A.carriers : Set (ArrayCarrier P)).Pairwise fun p q => tag p = tag q →
    (arrayFootprint movie (A.atom p) scale).SeparatedBy (arrayFootprint movie (A.atom q) scale) (gap : ℤ)

namespace EndpointArrayPlacement

variable {P : Finset (Box 4)} {movie : Fin 4} {scale : ℕ}
  {M : ℕ+} {events : ℕ} {room : MovieEndpointTag M events → HalfOpenLatticeBox 3}
  {reverse : Bool} {gap : ℕ} {A B : ArrayBoundary P movie scale}

def transfer (X : EndpointArrayPlacement room reverse gap A) (h : A.PhaseMatched M B) :
    EndpointArrayPlacement room reverse gap B where
  tag := X.tag
  side := fun p hp => X.side p (h.1.symm ▸ hp)
  residue := fun p hp => (X.residue p (h.1.symm ▸ hp)).trans (h.2 p (h.1.symm ▸ hp))
  nested := fun p hp => X.nested p (h.1.symm ▸ hp)
  sameRoomSeparated := fun _ hp _ hq hn he => X.sameRoomSeparated (h.1.symm ▸ hp) (h.1.symm ▸ hq) hn he

end EndpointArrayPlacement

namespace PrefixArrayHistory

variable {P : Finset (Box 4)} {movie : Fin 4} {scale n : ℕ}
  {initial : ArrayBoundary P movie scale} {born : Fin n → ArrayBoundary P movie scale}
  {M : ℕ+} {events : ℕ} {room : MovieEndpointTag M events → HalfOpenLatticeBox 3}
  {reverse : Bool} {gap : ℕ}

/-- The cap and real event batches retain their endpoint tags in the
assembled prefix. Tags belonging to different batches have distinct
origin labels. Phase normalization preserves the resulting placement. -/
theorem exists_endpointArrayPlacement
    (H : PrefixArrayHistory initial born) (k : ℕ) (L : EndpointArrayPlacement room reverse gap initial)
    (E : ∀ e, EndpointArrayPlacement room reverse gap (born e))
    (origin : Option (Fin n) → Option (Fin events)) (hOrigin : Function.Injective origin)
    (hL : ∀ p ∈ initial.carriers, (L.tag p).1 = origin none)
    (hE : ∀ e p, p ∈ (born e).carriers → ((E e).tag p).1 = origin (some e)) :
    Nonempty (EndpointArrayPlacement room reverse gap (H.state k)) := by
  let family : Option (Fin n) → ArrayBoundary P movie scale := Option.elim' initial born
  let Pk : (i : Option (Fin n)) → EndpointArrayPlacement room reverse gap (family i)
    | none => L
    | some e => E e
  let owners (p : ArrayCarrier P) (i : Option (Fin n)) :=
    p ∈ (family i).carriers ∧ (H.state k).atom p = (family i).atom p
  have hOwner (p : ArrayCarrier P) (hp : p ∈ (H.state k).carriers) : ∃ i, owners p i := by
    rw [H.carriers k] at hp
    rcases Finset.mem_union.mp hp with hp | hp
    · exact ⟨none, hp, H.initial_atom k p hp⟩
    · obtain ⟨e, he, hp⟩ := Finset.mem_biUnion.mp hp
      exact ⟨some e, hp, H.born_atom k e (Finset.mem_filter.mp he).2 p hp⟩
  let owner (p : ArrayCarrier P) : Option (Fin n) :=
    if h : p ∈ (H.state k).carriers then (hOwner p h).choose else none
  have hOwn (p : ArrayCarrier P) (hp : p ∈ (H.state k).carriers) : owners p (owner p) := by
    simpa only [owner, dif_pos hp] using (hOwner p hp).choose_spec
  have hLabel (i : Option (Fin n)) (p : ArrayCarrier P) (hp : p ∈ (family i).carriers) :
      ((Pk i).tag p).1 = origin i := by
    cases i with
    | none => exact hL p hp
    | some e => exact hE e p hp
  let tag (p : ArrayCarrier P) := (Pk (owner p)).tag p
  refine ⟨⟨tag, fun p hp => (Pk (owner p)).side p (hOwn p hp).1, ?_, ?_, ?_⟩⟩
  · intro p hp
    have ha := congrArg Atom.height (hOwn p hp).2
    change (H.state k).height p = (family (owner p)).height p at ha
    rw [ha]
    exact (Pk (owner p)).residue p (hOwn p hp).1
  · intro p hp
    rw [(hOwn p hp).2]
    exact (Pk (owner p)).nested p (hOwn p hp).1
  · intro p hp q hq hn he
    have he' : owner p = owner q := hOrigin (by
      rw [← hLabel (owner p) p (hOwn p hp).1, ← hLabel (owner q) q (hOwn q hq).1]
      exact congrArg Prod.fst he)
    have hq' : q ∈ (family (owner p)).carriers := he'.symm ▸ (hOwn q hq).1
    have ht : (Pk (owner p)).tag p = (Pk (owner p)).tag q := by
      change (Pk (owner p)).tag p = (Pk (owner q)).tag q at he
      rwa [← he'] at he
    rw [(hOwn p hp).2, (hOwn q hq).2, ← he']
    exact (Pk (owner p)).sameRoomSeparated (hOwn p hp).1 hq' hn ht

end PrefixArrayHistory
end ContinuousRectangleTilings.ProjectedArray
