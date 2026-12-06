import Theorems.RectangleTilingsCollectedArrayInventory
import Theorems.RectangleTilingsStationaryDuringBirth

/-! Coherent exact stored arrays at every prefix of the real event order.
Every carrier keeps the height of its actual originating cap or event. -/

set_option autoImplicit false
set_option maxHeartbeats 3800000
noncomputable section

namespace ContinuousRectangleTilings.ProjectedArray

open scoped Classical

def arrayBirthPrefix (n k : ℕ) : Finset (Fin n) := Finset.univ.filter fun e => e.val < k

theorem arrayBirthPrefix_zero (n : ℕ) : arrayBirthPrefix n 0 = ∅ := by
  ext e
  simp [arrayBirthPrefix]

theorem arrayBirthPrefix_all (n : ℕ) : arrayBirthPrefix n n = Finset.univ := by
  ext e
  simp [arrayBirthPrefix]

theorem arrayBirthPrefix_succ {n k : ℕ} (hk : k < n) :
    arrayBirthPrefix n (k + 1) = insert ⟨k, hk⟩ (arrayBirthPrefix n k) := by
  ext e
  simp only [arrayBirthPrefix, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
  have he : e = ⟨k, hk⟩ ↔ e.val = k := Fin.ext_iff
  rw [he]
  omega

structure PrefixArrayHistory {P : Finset (Box 4)} {movie : Fin 4} {scale n : ℕ}
    (initial : ArrayBoundary P movie scale) (born : Fin n → ArrayBoundary P movie scale) where
  state : ℕ → ArrayBoundary P movie scale
  carriers : ∀ k, (state k).carriers = initial.carriers ∪
    (arrayBirthPrefix n k).biUnion (fun e => (born e).carriers)
  initial_atom : ∀ k p, p ∈ initial.carriers → (state k).atom p = initial.atom p
  born_atom : ∀ k e, e.val < k → ∀ p ∈ (born e).carriers, (state k).atom p = (born e).atom p
  height_coherent : ∀ k l p, (state k).height p = (state l).height p
  support : ∀ k, (state k).footprintSupport = initial.footprintSupport ∪
    (arrayBirthPrefix n k).biUnion (fun e => (born e).footprintSupport)
  future_disjoint : ∀ k e, k ≤ e.val → Disjoint (state k).footprintSupport (born e).footprintSupport

/-- One actual global collection is restricted at each prefix. No
new choices or common-height assumptions are made between prefixes. -/
theorem exists_prefixArrayHistory {P : Finset (Box 4)} {movie : Fin 4} {scale n : ℕ}
    (initial : ArrayBoundary P movie scale) (born : Fin n → ArrayBoundary P movie scale)
    (hScale : 0 < scale)
    (hInitial : ∀ e, Disjoint initial.footprintSupport (born e).footprintSupport)
    (hBorn : Pairwise fun e f => Disjoint (born e).footprintSupport (born f).footprintSupport) :
    Nonempty (PrefixArrayHistory initial born) := by
  let family : Option (Fin n) → ArrayBoundary P movie scale := Option.elim' initial born
  have hApart : ((Finset.univ : Finset (Option (Fin n))) : Set (Option (Fin n))).PairwiseDisjoint
      (fun e => (family e).footprintSupport) := by
    intro e _ f _ hef
    cases e with
    | none =>
      cases f with
      | none => exact (hef rfl).elim
      | some f => exact hInitial f
    | some e =>
      cases f with
      | none => exact (hInitial e).symm
      | some f => exact hBorn (fun h => hef (congrArg some h))
  obtain ⟨master, hMaster, hAtom, _⟩ := ArrayBoundary.exists_collectedInventory Finset.univ family hScale hApart
  let keys (k : ℕ) := initial.carriers ∪ (arrayBirthPrefix n k).biUnion fun e => (born e).carriers
  have hKeys (k : ℕ) : keys k ⊆ master.carriers := by
    intro p hp
    rw [hMaster]
    rcases Finset.mem_union.mp hp with hp | hp
    · exact Finset.mem_biUnion.mpr ⟨none, Finset.mem_univ _, hp⟩
    · obtain ⟨e, _, hp⟩ := Finset.mem_biUnion.mp hp
      exact Finset.mem_biUnion.mpr ⟨some e, Finset.mem_univ _, hp⟩
  let state (k : ℕ) : ArrayBoundary P movie scale :=
    ⟨keys k, master.height, fun _ hp _ hq hne => master.disjoint (hKeys k hp) (hKeys k hq) hne⟩
  have hStateAtom (k : ℕ) (p : ArrayCarrier P) : (state k).atom p = master.atom p := rfl
  have hInitialAtom (k : ℕ) (p : ArrayCarrier P) (hp : p ∈ initial.carriers) :
      (state k).atom p = initial.atom p := hAtom none (Finset.mem_univ _) p hp
  have hBornAtom (k : ℕ) (e : Fin n) (_ : e.val < k) (p : ArrayCarrier P) (hp : p ∈ (born e).carriers) :
      (state k).atom p = (born e).atom p := hAtom (some e) (Finset.mem_univ _) p hp
  have hSupport (k : ℕ) : (state k).footprintSupport = initial.footprintSupport ∪
      (arrayBirthPrefix n k).biUnion (fun e => (born e).footprintSupport) := by
    ext x
    simp only [ArrayBoundary.footprintSupport, Finset.mem_union, Finset.mem_biUnion]
    constructor
    · rintro ⟨p, hp, hx⟩
      change p ∈ keys k at hp
      rcases Finset.mem_union.mp hp with hp | hp
      · exact Or.inl ⟨p, hp, (hInitialAtom k p hp) ▸ hx⟩
      · obtain ⟨e, he, hp⟩ := Finset.mem_biUnion.mp hp
        have hlt : e.val < k := (Finset.mem_filter.mp he).2
        exact Or.inr ⟨e, he, p, hp, (hBornAtom k e hlt p hp) ▸ hx⟩
    · rintro (⟨p, hp, hx⟩ | ⟨e, he, p, hp, hx⟩)
      · exact ⟨p, Finset.mem_union_left _ hp, (hInitialAtom k p hp).symm ▸ hx⟩
      · have hlt : e.val < k := (Finset.mem_filter.mp he).2
        exact ⟨p, Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨e, he, hp⟩),
          (hBornAtom k e hlt p hp).symm ▸ hx⟩
  refine ⟨⟨state, fun _ => rfl, hInitialAtom, hBornAtom, fun _ _ _ => rfl, hSupport, ?_⟩⟩
  intro k e hke
  rw [hSupport]
  apply Finset.disjoint_union_left.mpr
  refine ⟨hInitial e, Finset.disjoint_left.mpr ?_⟩
  intro x hx hy
  obtain ⟨f, hf, hx⟩ := Finset.mem_biUnion.mp hx
  have hlt : f.val < k := (Finset.mem_filter.mp hf).2
  have hne : f ≠ e := by intro h; subst f; omega
  exact Finset.disjoint_left.mp (hBorn hne) hx hy

namespace PrefixArrayHistory

variable {P : Finset (Box 4)} {movie : Fin 4} {scale n : ℕ}
variable {initial : ArrayBoundary P movie scale} {born : Fin n → ArrayBoundary P movie scale}

theorem initial_phase (H : PrefixArrayHistory initial born) (M : ℕ) :
    (H.state 0).PhaseMatched M initial := by
  refine ⟨by rw [H.carriers, arrayBirthPrefix_zero]; simp, fun p hp => ?_⟩
  have hi : p ∈ initial.carriers := by simpa only [H.carriers, arrayBirthPrefix_zero,
    Finset.biUnion_empty, Finset.union_empty] using hp
  have he := congrArg Atom.height (H.initial_atom 0 p hi)
  change (H.state 0).height p = initial.height p at he
  rw [he]

theorem next_carriers (H : PrefixArrayHistory initial born) {k : ℕ} (hk : k < n) :
    (H.state (k + 1)).carriers = (H.state k).carriers ∪ (born ⟨k, hk⟩).carriers := by
  rw [H.carriers (k + 1), H.carriers k, arrayBirthPrefix_succ hk, Finset.biUnion_insert]
  simp only [Finset.union_comm, Finset.union_left_comm]

/-- Actual birth-stage outputs match the next prefix by individual
carrier residues; born heights remain literal and old heights may be
their checked modulo representatives. -/
theorem birth_output_phase (H : PrefixArrayHistory initial born) (M : ℕ) {k : ℕ} (hk : k < n)
    (R : ArrayBoundary P movie scale)
    (hCarriers : R.carriers = (H.state k).carriers ∪ (born ⟨k, hk⟩).carriers)
    (hOld : ∀ p ∈ (H.state k).carriers, Nat.ModEq M (R.height p) ((H.state k).height p))
    (hNew : ∀ p ∈ (born ⟨k, hk⟩).carriers, R.height p = (born ⟨k, hk⟩).height p) :
    R.PhaseMatched M (H.state (k + 1)) := by
  refine ⟨hCarriers.trans (H.next_carriers hk).symm, fun p hp => ?_⟩
  rw [hCarriers] at hp
  rcases Finset.mem_union.mp hp with hp | hp
  · rw [← H.height_coherent k (k + 1) p]
    exact hOld p hp
  · have he := congrArg Atom.height (H.born_atom (k + 1) ⟨k, hk⟩ (by simp) p hp)
    change (H.state (k + 1)).height p = (born ⟨k, hk⟩).height p at he
    rw [hNew p hp, he]

end PrefixArrayHistory
end ContinuousRectangleTilings.ProjectedArray
