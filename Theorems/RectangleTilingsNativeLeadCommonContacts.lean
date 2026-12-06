import Theorems.RectangleTilingsCohortLayoutFamily
import Theorems.RectangleTilingsNativeLeadBulkReadback

/-! Register actual regular and native lead tubes in the same projected exterior. -/
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 15000
noncomputable section

namespace ContinuousRectangleTilings

open RectilinearNetworkSkeleton

private theorem disjoint_cells_of_separation {A B : HalfOpenLatticeBox 3} (h : A.SeparatedBy B 1) :
    Disjoint A.cells B.cells := by
  apply Set.disjoint_left.mpr
  intro x hx hy
  exact Finset.disjoint_left.mp (h.disjoint_finsetCells (by norm_num))
    ((A.mem_finsetCells_iff _).mpr hx) ((B.mem_finsetCells_iff _).mpr hy)

/-- The exact center attachments and all native receiving corners
follow from the physical corridor profiles. Stationary padded nodes
may use any receiving axis; only owners of native leads use axis two. -/
theorem ProtectedNetworkLayout.nativeLead_commonContacts
    {V E J κ σ : Type} [Fintype V] [Fintype κ] [Fintype σ]
    (B : HalfOpenLatticeBox 3) (R : κ → HalfOpenLatticeBox 3) (stationary : σ → HalfOpenLatticeBox 3)
    (mesh : ℕ) (hMesh : 0 < mesh) (L : ProtectedNetworkLayout V E (mesh : ℤ))
    (owner : J → κ) (q : J → Site 3) (side : J → Bool) (remote : J → V)
    (normal : κ → Fin 3) (reflected : κ → Bool)
    (hOwn : ∀ i, normal (owner i) = 2 ∧ reflected (owner i) = side i)
    (hRoom : ∀ i, L.room (remote i) = placedGridRoom mesh (q i) ∧
      L.roomCore (remote i) = placedGridCore mesh (q i))
    (hR : ∀ p j, (R p).lower j < (R p).upper j)
    (hFit : ∀ i j, j ≠ (2 : Fin 3) →
      (R (owner i)).lower j ≤ (placedGridRoom mesh (q i)).lower j ∧
        (placedGridRoom mesh (q i)).upper j ≤ (R (owner i)).upper j) :
    let node : (κ ⊕ σ) ⊕ V → HalfOpenLatticeBox 3 := Sum.elim (Sum.elim R stationary) L.room
    let outer (i : E ⊕ J) := i.elim L.corridor
      (fun j => nativeWideLeadTube (R (owner j)) mesh (q j) (side j) false)
    let core (i : E ⊕ J) := i.elim L.corridorCore
      (fun j => nativeWideLeadTube (R (owner j)) mesh (q j) (side j) true)
    let axis (i : E ⊕ J) := i.elim L.axis (fun _ => 2)
    Pairwise (fun p r => (node p).SeparatedBy (node r) 1) →
    (∀ i, TubeEndAttachment Finset.univ B node (outer i) (core i) (axis i)) ∧
    (∀ v i, ∀ x ∈ (L.room v).cells,
      x ∈ StraightCorridorShell.endSites (outer i) (core i) (axis i) →
      ∀ j ≠ axis i, (L.roomCore v).lower j ≤ x j ∧ x j < (L.roomCore v).upper j) ∧
    (∀ p i, enclosureFaceInnerCornerSite (R p) (normal p) (reflected p) ∉
      StraightCorridorShell.endSites (outer i) (core i) (axis i)) := by
  classical
  intro node outer core axis hApart
  have hMg := Int.natCast_pos.mpr hMesh
  have hCore (i : J) (j : Fin 3) (hj : j ≠ 2) :
      (R (owner i)).lower j ≤ (placedGridCore mesh (q i)).lower j ∧
        (placedGridCore mesh (q i)).upper j ≤ (R (owner i)).upper j := by
    have h := hFit i j hj
    simp only [placedGridRoom] at h
    simp only [placedGridCore]
    omega
  have hNativeRoom (p : κ) (v : V) : Disjoint (R p).cells (L.room v).cells :=
    disjoint_cells_of_separation (hApart (show (Sum.inl (Sum.inl p) : (κ ⊕ σ) ⊕ V) ≠ Sum.inr v from Sum.inl_ne_inr))
  have hNodeApart (p r : κ) (hne : p ≠ r) : Disjoint (R p).cells (R r).cells :=
    disjoint_cells_of_separation
      (hApart (show (Sum.inl (Sum.inl p) : (κ ⊕ σ) ⊕ V) ≠ Sum.inl (Sum.inl r) from
        fun h => hne (Sum.inl.inj (Sum.inl.inj h))))
  have hRoomApart (v u : V) (hne : v ≠ u) : Disjoint (L.room v).cells (L.room u).cells :=
    disjoint_cells_of_separation
      (hApart (show (Sum.inr v : (κ ⊕ σ) ⊕ V) ≠ Sum.inr u from fun h => hne (Sum.inr.inj h)))
  refine ⟨?_, ?_, ?_⟩
  · rintro (e | i)
    · exact L.linkTubeAttachment hMg Finset.univ B node Sum.inr (fun v => ⟨Finset.mem_univ _, rfl⟩) e
    · exact nativeWideLead_attached Finset.univ B node (.inl (.inl (owner i))) (.inr (remote i))
        (Finset.mem_univ _) (Finset.mem_univ _) mesh (q i) (side i) (hRoom i).1 (hR (owner i) 2) hMesh (hCore i)
  · intro v e x hx he j hj
    rcases e with e | i
    · exact L.link_endSites_in_roomCoreTangents hMg v e x hx he j hj
    · rcases nativeWideLead_endSites_in_attached_nodes (R (owner i)) mesh (q i) (side i) hMesh
        (hR (owner i) 2) (hCore i) he with h | ⟨h, ht⟩
      · exact (Set.disjoint_left.mp (hNativeRoom _ v) h hx).elim
      · have hRemote : x ∈ (L.room (remote i)).cells := (hRoom i).1.symm ▸ h
        by_cases hr : v = remote i
        · subst v
          rw [(hRoom i).2]
          exact ht j hj
        · exact (Set.disjoint_left.mp (hRoomApart v (remote i) hr) hx hRemote).elim
  · intro p e hEnd
    let x := enclosureFaceInnerCornerSite (R p) (normal p) (reflected p)
    have hx : x ∈ (R p).cells := enclosureFaceInnerCornerSite_mem _ _ _ (hR p)
    rcases e with e | i
    · rcases hEnd.1 with he | he
      · have hh := (L.leftProfile e).endSite_mem_room (L.room_positive_of_margin hMg _ _)
          ((L.roomMargins _).nested hMg.le) he hEnd.2
        exact Set.disjoint_left.mp (hNativeRoom p _) hx hh.1
      · have hh := (L.rightProfile e).endSite_mem_room (L.room_positive_of_margin hMg _ _)
          ((L.roomMargins _).nested hMg.le) he hEnd.2
        exact Set.disjoint_left.mp (hNativeRoom p _) hx hh.1
    · by_cases ho : p = owner i
      · subst p
        have hNear := (hFit i 0 (by decide)).1
        simp only [placedGridRoom] at hNear
        have hSide : (R (owner i)).lower 0 < (placedGridCore mesh (q i)).lower 0 := by
          simp only [placedGridCore]
          omega
        apply nativeWideLead_innerCorner_not_end _ _ _ _ hSide
        simpa only [(hOwn i).1, (hOwn i).2] using hEnd
      · rcases nativeWideLead_endSites_in_attached_nodes (R (owner i)) mesh (q i) (side i) hMesh
          (hR (owner i) 2) (hCore i) hEnd with h | ⟨h, _⟩
        · exact Set.disjoint_left.mp (hNodeApart p (owner i) ho) hx h
        · exact Set.disjoint_left.mp (hNativeRoom p (remote i)) hx ((hRoom i).1.symm ▸ h)

end ContinuousRectangleTilings
