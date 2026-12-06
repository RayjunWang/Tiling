import Theorems.RectangleTilingsNativeLeadsWithRawRegistry
import Theorems.RectangleTilingsActualNativeProjectedExterior

/-! Full disjointness of actual ordinary and native tubes in the projected event atlas. -/
set_option autoImplicit false
set_option maxHeartbeats 650000
noncomputable section

namespace ContinuousRectangleTilings.ProtectedNetworkLayout

open RectilinearNetworkSkeleton

variable {V E J κ σ : Type} [Fintype V] [Fintype E] {mesh : ℕ}
  (L : ProtectedNetworkLayout V E (mesh : ℤ))

private theorem finset_disjoint_to_cells {A B : HalfOpenLatticeBox 3}
    (h : Disjoint A.finsetCells B.finsetCells) : Disjoint A.cells B.cells := by
  apply Set.disjoint_left.mpr
  intro x hx hy
  exact Finset.disjoint_left.mp h ((A.mem_finsetCells_iff x).mpr hx) ((B.mem_finsetCells_iff x).mpr hy)

private theorem box_in_arena (p : V ⊕ E) :
    (L.outerBox p).finsetCells ⊆ L.arena := by
  intro x hx
  exact Finset.mem_biUnion.mpr ⟨p, Finset.mem_univ _, hx⟩

theorem actualEventTubes_disjoint
    (R guard : κ → HalfOpenLatticeBox 3) (stationary : σ → HalfOpenLatticeBox 3)
    (owner : J → κ) (q : J → Site 3) (side : J → Bool)
    (hRaw : ∀ p, (R p).IsNestedIn (guard p))
    (hGuard : Pairwise fun p r => (guard p).SeparatedBy (guard r) 1)
    (hRegRaw : ∀ p, Disjoint L.arena (R p).finsetCells)
    (hRegStat : ∀ p, Disjoint L.arena (stationary p).finsetCells)
    (hLead : ∀ t, (nativeWideLeadTube (R (owner t)) mesh (q t) (side t) false).IsNestedIn (guard (owner t)))
    (hRegLead : ∀ t, Disjoint L.arena (nativeWideLeadTube (R (owner t)) mesh (q t) (side t) false).finsetCells)
    (hLeadStat : ∀ t p, Disjoint (nativeWideLeadTube (R (owner t)) mesh (q t) (side t) false).cells (stationary p).cells)
    (hLeads : Pairwise fun t u => Disjoint
      (nativeWideLeadTube (R (owner t)) mesh (q t) (side t) false).finsetCells
      (nativeWideLeadTube (R (owner u)) mesh (q u) (side u) false).finsetCells) :
    let node : (κ ⊕ σ) ⊕ V → HalfOpenLatticeBox 3 := Sum.elim (Sum.elim R stationary) L.room
    let outer : E ⊕ J → HalfOpenLatticeBox 3 := Sum.elim L.corridor
      (fun t => nativeWideLeadTube (R (owner t)) mesh (q t) (side t) false)
    (∀ t p, Disjoint (outer t).cells (node p).cells) ∧
      Pairwise fun t u => Disjoint (outer t).finsetCells (outer u).finsetCells := by
  intro node outer
  have nativeRaw (t : J) (p : κ) :
      Disjoint (nativeWideLeadTube (R (owner t)) mesh (q t) (side t) false).cells (R p).cells := by
    by_cases he : owner t = p
    · subst p
      exact (nativeWideLead_disjoint_ownNodes (R (owner t)) mesh (q t) (side t)).1
    · exact finset_disjoint_to_cells (((hGuard he).disjoint_finsetCells (by norm_num)).mono
        (hLead t).finsetCells_subset (hRaw p).finsetCells_subset)
  have linkIn (e : E) : (L.corridor e).finsetCells ⊆ L.arena := L.box_in_arena (.inr e)
  have roomIn (v : V) : (L.room v).finsetCells ⊆ L.arena := L.box_in_arena (.inl v)
  have linkAvoidRoom (e : E) (v : V) :
      Disjoint (L.corridor e).finsetCells (L.room v).finsetCells := by
    have h := @L.outer_disjoint (Sum.inr e) (Sum.inl v) Sum.inr_ne_inl
    simpa only [Sum.elim_inr, Sum.elim_inl] using h
  have linkAvoidLink (e d : E) (h : e ≠ d) :
      Disjoint (L.corridor e).finsetCells (L.corridor d).finsetCells := by
    have hh := @L.outer_disjoint (Sum.inr e) (Sum.inr d) (fun he => h (Sum.inr.inj he))
    simpa only [Sum.elim_inr] using hh
  refine ⟨?_, ?_⟩
  · rintro (e | t) ((p | p) | v) <;> dsimp only [outer, node, Sum.elim_inl, Sum.elim_inr]
    · exact finset_disjoint_to_cells ((hRegRaw p).mono_left (linkIn e))
    · exact finset_disjoint_to_cells ((hRegStat p).mono_left (linkIn e))
    · exact finset_disjoint_to_cells (linkAvoidRoom e v)
    · exact nativeRaw t p
    · exact hLeadStat t p
    · exact finset_disjoint_to_cells ((hRegLead t).symm.mono_right (roomIn v))
  · rintro (e | t) (d | u) hne <;> dsimp only [outer, Sum.elim_inl, Sum.elim_inr]
    · exact linkAvoidLink e d (fun he => hne (congrArg Sum.inl he))
    · exact (hRegLead u).mono_left (linkIn e)
    · exact (hRegLead t).symm.mono_right (linkIn d)
    · exact hLeads (fun he => hne (congrArg Sum.inr he))

end ContinuousRectangleTilings.ProtectedNetworkLayout

