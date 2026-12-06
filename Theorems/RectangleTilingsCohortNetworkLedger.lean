import Theorems.RectangleTilingsRegularLeadCohortCore

/-! Exact indexing of all late cohort rooms and tubes in the common exterior. -/
set_option autoImplicit false
set_option maxHeartbeats 2600000
noncomputable section

namespace ContinuousRectangleTilings

/-- List each occupied core and arm once, followed by each literal
internal corridor core. This is exactly the occupied room convention
used by the coarse exterior. -/
theorem ProtectedNetworkLayout.innerNetwork_eq_rooms_union_links
    {V E : Type} [Fintype V] [Fintype E] {g : ℤ} (L : ProtectedNetworkLayout V E g) :
    L.innerNetwork =
      (Finset.univ.biUnion fun v => roomInnerNetwork (L.room v) (L.roomCore v) (L.arms v)) ∪
        Finset.univ.biUnion (fun e => (L.corridorCore e).finsetCells) := by
  classical
  ext x
  simp only [ProtectedNetworkLayout.innerNetwork, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_union]
  constructor
  · rintro ⟨v | e, h⟩
    · exact Or.inl ⟨v, h⟩
    · exact Or.inr ⟨e, h⟩
  · rintro (⟨v, h⟩ | ⟨e, h⟩)
    · exact ⟨Sum.inl v, h⟩
    · exact ⟨Sum.inr e, h⟩

/-- Assemble all the literal late parts of an event under their actual
room/edge/lead indices. This identifies the reserved projected region
seen by the common chart with the union of the individual cohort cores. -/
theorem cohortLateRegions_eq_global_occupied
    {τ : Type} [Fintype τ] {V E κ : τ → Type}
    [∀ z, Fintype (V z)] [∀ z, Fintype (E z)] [∀ z, Fintype (κ z)] {g : τ → ℤ}
    (L : ∀ z, ProtectedNetworkLayout (V z) (E z) (g z))
    (lead : ∀ z, κ z → HalfOpenLatticeBox 3) :
    let coreBox : (Σ z, E z) ⊕ (Σ z, κ z) → HalfOpenLatticeBox 3 :=
      Sum.elim (fun e => (L e.1).corridorCore e.2) (fun t => lead t.1 t.2)
    let room (v : Σ z, V z) := roomInnerNetwork ((L v.1).room v.2) ((L v.1).roomCore v.2) ((L v.1).arms v.2)
    (Finset.univ.biUnion fun z => (L z).innerNetwork ∪ Finset.univ.biUnion (fun t => (lead z t).finsetCells)) =
      (Finset.univ.biUnion fun e => (coreBox e).finsetCells) ∪ Finset.univ.biUnion room := by
  classical
  intro coreBox room
  ext x
  simp only [ProtectedNetworkLayout.innerNetwork_eq_rooms_union_links, Finset.mem_biUnion, Finset.mem_univ,
    true_and, Finset.mem_union]
  constructor
  · rintro ⟨z, (⟨v, h⟩ | ⟨e, h⟩) | ⟨t, h⟩⟩
    · exact Or.inr ⟨⟨z, v⟩, h⟩
    · exact Or.inl ⟨Sum.inl ⟨z, e⟩, h⟩
    · exact Or.inl ⟨Sum.inr ⟨z, t⟩, h⟩
  · rintro (⟨⟨z, e⟩ | ⟨z, t⟩, h⟩ | ⟨⟨z, v⟩, h⟩)
    · exact ⟨z, Or.inl (Or.inr ⟨e, h⟩)⟩
    · exact ⟨z, Or.inr ⟨t, h⟩⟩
    · exact ⟨z, Or.inl (Or.inl ⟨v, h⟩)⟩

end ContinuousRectangleTilings
