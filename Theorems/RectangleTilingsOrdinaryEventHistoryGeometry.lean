import Theorems.RectangleTilingsOrdinaryHeldStationaryRegistry
import Theorems.RectangleTilingsScheduledOrdinaryCutPadding

/-! Exact history masks come from the disjoint positive stationary enclosure registry. -/
set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings.LiteralCohortTags

open OrdinaryStationaryAtlas

/-- Run reservations, grouped held rooms, and parked lanes retain their
separate literal interiors in the atlas. Their exact masks automatically
satisfy the ordinary event's history separation hypotheses. -/
theorem OrdinaryStationaryAtlas.event_history_geometry
    {Q : Finset (Box 3)} {B : HalfOpenLatticeBox 3} {phase : Site 3} {mesh fat width : ℕ}
    {ρ η κ ν : Type} [Fintype ρ] [Fintype η] [Fintype κ]
    (run : ρ → Finset (Site 3)) (held : η → Finset (Site 3)) (lanes : κ → Finset (Site 3))
    (normal : ρ ⊕ (η ⊕ κ) → Fin 3)
    (Atlas : OrdinaryStationaryAtlas Q B phase mesh fat width (Sum.elim run (Sum.elim held lanes)) normal)
    (I : Finset ν) (ordinary : ν → HalfOpenLatticeBox 3)
    (hApart : ∀ v ∈ I, ∀ p, (ordinary v).SeparatedBy (Atlas.box p) 1) :
    let runMask := Finset.univ.biUnion run
    let heldMask := Finset.univ.biUnion held
    let laneMask := Finset.univ.biUnion lanes
    Finset.univ.biUnion (Sum.elim run (Sum.elim held lanes)) = runMask ∪ (heldMask ∪ laneMask) ∧
      Disjoint heldMask laneMask ∧
      heldMask ∪ laneMask ⊆ B.finsetCells \ ((I.biUnion fun v => (ordinary v).finsetCells) ∪ runMask) := by
  intro runMask heldMask laneMask
  have hCombined (x : Site 3) (hx : x ∈ heldMask ∪ laneMask) :
      ∃ p : η ⊕ κ, x ∈ (Sum.elim held lanes) p := by
    rcases Finset.mem_union.mp hx with h | h
    · obtain ⟨p, _, hx⟩ := Finset.mem_biUnion.mp h
      exact ⟨.inl p, hx⟩
    · obtain ⟨p, _, hx⟩ := Finset.mem_biUnion.mp h
      exact ⟨.inr p, hx⟩
  refine ⟨by rw [appendedMask, appendedMask], ?_, ?_⟩
  · apply Finset.disjoint_left.mpr
    intro x hx hy
    obtain ⟨p, _, hx⟩ := Finset.mem_biUnion.mp hx
    obtain ⟨q, _, hy⟩ := Finset.mem_biUnion.mp hy
    have hp : x ∈ (Atlas.box (.inr (.inl p))).finsetCells := Atlas.contains (.inr (.inl p)) hx
    have hq : x ∈ (Atlas.box (.inr (.inr q))).finsetCells := Atlas.contains (.inr (.inr q)) hy
    have hne : (Sum.inr (Sum.inl p) : ρ ⊕ (η ⊕ κ)) ≠ .inr (.inr q) := by
      intro h
      cases Sum.inr.inj h
    exact Finset.disjoint_left.mp ((Atlas.separated hne).disjoint_finsetCells (by norm_num)) hp hq
  · intro x hx
    obtain ⟨p, hpx⟩ := hCombined x hx
    have hp : x ∈ (Atlas.box (.inr p)).finsetCells := Atlas.contains (.inr p) hpx
    apply Finset.mem_sdiff.mpr
    refine ⟨(Atlas.nested (.inr p)).finsetCells_subset hp, ?_⟩
    intro h
    rcases Finset.mem_union.mp h with h | h
    · obtain ⟨v, hv, hxv⟩ := Finset.mem_biUnion.mp h
      exact Finset.disjoint_left.mp ((hApart v hv (.inr p)).disjoint_finsetCells (by norm_num)) hxv hp
    · obtain ⟨q, _, hxq⟩ := Finset.mem_biUnion.mp h
      have hq : x ∈ (Atlas.box (.inl q)).finsetCells := Atlas.contains (.inl q) hxq
      have hne : (Sum.inl q : ρ ⊕ (η ⊕ κ)) ≠ Sum.inr p := by simp
      exact Finset.disjoint_left.mp ((Atlas.separated hne).disjoint_finsetCells (by norm_num)) hq hp

end ContinuousRectangleTilings.LiteralCohortTags
