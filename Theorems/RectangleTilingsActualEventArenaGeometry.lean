import Theorems.RectangleTilingsActualEventResidualReadback

/-! Exact disjointness and ambient containment of the completed event arenas. -/
set_option autoImplicit false
set_option maxHeartbeats 5100000
noncomputable section

namespace ContinuousRectangleTilings.LiteralCohortTags

open RectilinearNetworkSkeleton

private theorem disjoint_finset_of_separated_boxes {A B : HalfOpenLatticeBox 3}
    (h : A.SeparatedBy B 1) : Disjoint A.finsetCells B.finsetCells :=
  h.disjoint_finsetCells (by norm_num)

private theorem biUnion_split_pair {J : Type} {I : Finset J}
    (f g : J → Finset (Site 3)) :
    (I.biUnion fun t => f t ∪ g t) = I.biUnion f ∪ I.biUnion g := by
  ext x
  simp only [Finset.mem_biUnion, Finset.mem_union]
  constructor
  · rintro ⟨t, ht, h | h⟩
    · exact Or.inl ⟨t, ht, h⟩
    · exact Or.inr ⟨t, ht, h⟩
  · rintro (⟨t, ht, h⟩ | ⟨t, ht, h⟩)
    · exact ⟨t, ht, Or.inl h⟩
    · exact ⟨t, ht, Or.inr h⟩

/-- The ordinary pieces keep the literal slot table, and a direct
collar keeps its actual owning source. Geometry between different
owners follows from their prepared guard boxes. -/
theorem actualEventArena_geometry {ι U : Type} [Fintype U]
    (S : Finset ι) (level : ι → ℤ) (len : ι → ℕ) (start top : ℤ)
    (B : HalfOpenLatticeBox 3) (R : ↥S → HalfOpenLatticeBox 3)
    (input path : Slot S level len start top → Finset (Site 3))
    (late : Cut S level len start top → Finset (Site 3))
    (direct : U → Finset (Site 3)) (directOwner : U → ↥S)
    (parked : ↥S → Finset (Site 3)) (stationary : Finset (Site 3))
    (hOwnerApart : Pairwise fun v w => (R v).SeparatedBy (R w) 1)
    (hR : ∀ v, (R v).IsNestedIn B)
    (hSlot : ∀ t, input t ∪ path t ⊆ (R (eventOwner S level len start top t)).finsetCells)
    (hDirect : ∀ u, direct u ⊆ (R (directOwner u)).finsetCells)
    (hPark : ∀ v, parked v ⊆ (R v).finsetCells)
    (hRStat : ∀ v, Disjoint (R v).finsetCells stationary)
    (hSlotLocal : ∀ t u, t ≠ u → eventOwner S level len start top t = eventOwner S level len start top u →
      Disjoint (input t ∪ path t) (input u ∪ path u))
    (hDirectOwner : Function.Injective directOwner)
    (hDirectSlot : ∀ u t, directOwner u = eventOwner S level len start top t →
      Disjoint (direct u) (input t ∪ path t))
    (hSlotPark : ∀ t, Disjoint (input t ∪ path t) (parked (eventOwner S level len start top t)))
    (hDirectPark : ∀ u, Disjoint (direct u) (parked (directOwner u)))
    (hInputPath : ∀ t, Disjoint (input t) (path t))
    (hLate : ∀ z, late z ⊆ B.finsetCells \ stationary)
    (hLateOwner : ∀ z v, Disjoint (late z) (R v).finsetCells)
    (hLateApart : Pairwise fun z w => Disjoint (late z) (late w)) :
    let core (z : Cut S level len start top) := ((groups S level len start top z).biUnion path) ∪ late z
    let arena (z : Cut S level len start top) := ((groups S level len start top z).biUnion input) ∪ core z
    let pieces : Cut S level len start top ⊕ U → Finset (Site 3) := Sum.elim arena direct
    let available := B.finsetCells \ ((Finset.univ.biUnion parked) ∪ stationary)
    (∀ z, Disjoint ((groups S level len start top z).biUnion input) (core z)) ∧
      (∀ t, pieces t ⊆ available) ∧ Pairwise (fun a b => Disjoint (pieces a) (pieces b)) := by
  classical
  intro core arena pieces available
  let own := eventOwner S level len start top
  let native (z : Cut S level len start top) :=
    (groups S level len start top z).biUnion fun t => input t ∪ path t
  have hArena (z : Cut S level len start top) : arena z = native z ∪ late z := by
    change (groups S level len start top z).biUnion input ∪
      ((groups S level len start top z).biUnion path ∪ late z) = _
    rw [← Finset.union_assoc, ← biUnion_split_pair input path]
  have slotPair : Pairwise fun t u => Disjoint (input t ∪ path t) (input u ∪ path u) := by
    intro t u hne
    by_cases he : own t = own u
    · exact hSlotLocal t u hne he
    · exact (disjoint_finset_of_separated_boxes (hOwnerApart he)).mono (hSlot t) (hSlot u)
  have directSlot (u : U) (t : Slot S level len start top) : Disjoint (direct u) (input t ∪ path t) := by
    by_cases he : directOwner u = own t
    · exact hDirectSlot u t he
    · exact (disjoint_finset_of_separated_boxes (hOwnerApart he)).mono (hDirect u) (hSlot t)
  have localAvailable (X : Finset (Site 3)) (v : ↥S)
      (hX : X ⊆ (R v).finsetCells) (hOwn : Disjoint X (parked v)) : X ⊆ available := by
    intro x hx
    refine Finset.mem_sdiff.mpr ⟨(hR v).finsetCells_subset (hX hx), ?_⟩
    intro h
    rcases Finset.mem_union.mp h with hp | hs
    · obtain ⟨w, _, hw⟩ := Finset.mem_biUnion.mp hp
      by_cases he : v = w
      · subst w
        exact Finset.disjoint_left.mp hOwn hx hw
      · exact Finset.disjoint_left.mp (disjoint_finset_of_separated_boxes (hOwnerApart he)) (hX hx) (hPark w hw)
    · exact Finset.disjoint_left.mp (hRStat v) (hX hx) hs
  have lateAvailable (z : Cut S level len start top) : late z ⊆ available := by
    intro x hx
    obtain ⟨hB, hS⟩ := Finset.mem_sdiff.mp (hLate z hx)
    refine Finset.mem_sdiff.mpr ⟨hB, ?_⟩
    intro h
    rcases Finset.mem_union.mp h with h | h
    · obtain ⟨v, _, hv⟩ := Finset.mem_biUnion.mp h
      exact Finset.disjoint_left.mp (hLateOwner z v) hx (hPark v hv)
    · exact hS h
  have lateNative (z w : Cut S level len start top) : Disjoint (late z) (native w) := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    obtain ⟨t, _, ht⟩ := Finset.mem_biUnion.mp hy
    exact Finset.disjoint_left.mp (hLateOwner z (own t)) hx (hSlot t ht)
  have nativePair : Pairwise fun z w => Disjoint (native z) (native w) := by
    intro z w hne
    apply Finset.disjoint_left.mpr
    intro x hz hw
    obtain ⟨t, ht, hxt⟩ := Finset.mem_biUnion.mp hz
    obtain ⟨u, hu, hxu⟩ := Finset.mem_biUnion.mp hw
    have htu : t ≠ u := fun he =>
      Finset.disjoint_left.mp (groups_pairwiseDisjoint S level len start top hne) ht (he.symm ▸ hu)
    exact Finset.disjoint_left.mp (slotPair htu) hxt hxu
  refine ⟨?_, ?_, ?_⟩
  · intro z
    apply Finset.disjoint_left.mpr
    intro x hx hy
    obtain ⟨t, ht, hxt⟩ := Finset.mem_biUnion.mp hx
    rcases Finset.mem_union.mp hy with hp | hL
    · obtain ⟨u, hu, hxu⟩ := Finset.mem_biUnion.mp hp
      by_cases h : t = u
      · subst u
        exact Finset.disjoint_left.mp (hInputPath t) hxt hxu
      · exact Finset.disjoint_left.mp (slotPair h) (Finset.mem_union_left _ hxt) (Finset.mem_union_right _ hxu)
    · exact Finset.disjoint_left.mp (hLateOwner z (own t)) hL (hSlot t (Finset.mem_union_left _ hxt))
  · rintro (z | u)
    · change arena z ⊆ available
      rw [hArena]
      exact Finset.union_subset (Finset.biUnion_subset.mpr fun t _ =>
        localAvailable _ (own t) (hSlot t) (hSlotPark t)) (lateAvailable z)
    · exact localAvailable _ (directOwner u) (hDirect u) (hDirectPark u)
  · have directArena (u : U) (z : Cut S level len start top) : Disjoint (direct u) (arena z) := by
      rw [hArena]
      refine Finset.disjoint_union_right.mpr ⟨?_, (hLateOwner z (directOwner u)).symm.mono_left (hDirect u)⟩
      apply Finset.disjoint_left.mpr
      intro x hx hz
      obtain ⟨t, _, ht⟩ := Finset.mem_biUnion.mp hz
      exact Finset.disjoint_left.mp (directSlot u t) hx ht
    rintro (z | u) (w | v) hn
    · have hne : z ≠ w := fun e => hn (congrArg Sum.inl e)
      change Disjoint (arena z) (arena w)
      rw [hArena z, hArena w]
      exact Finset.disjoint_union_left.mpr
        ⟨Finset.disjoint_union_right.mpr ⟨nativePair hne, (lateNative w z).symm⟩,
          Finset.disjoint_union_right.mpr ⟨lateNative z w, hLateApart hne⟩⟩
    · exact (directArena v z).symm
    · exact directArena u w
    · have he : directOwner u ≠ directOwner v := fun e => hn (congrArg Sum.inr (hDirectOwner e))
      exact (disjoint_finset_of_separated_boxes (hOwnerApart he)).mono (hDirect u) (hDirect v)

end ContinuousRectangleTilings.LiteralCohortTags

