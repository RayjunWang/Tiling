import Theorems.RectangleTilingsCollectorOuterBaseSliceExterior
import Theorems.RectangleTilingsRegisteredProducerSliceExterior

/-! A common-phase collector can be built in an aligned inner base,
while its original producers keep contacts with the actual ambient walls.
All literal normal slices of their union have connected nonempty exterior. -/

set_option autoImplicit false
set_option maxHeartbeats 4200000
noncomputable section

namespace ContinuousRectangleTilings.PrivateWrapper

open TerminalEscapes SparseDetours

theorem SelectedPlacement.all_slices_with_registered_producers_outer_base_edges {κ ι : Type} [Fintype κ]
    {J I : Finset ι} {T : κ → HalfOpenLatticeBox 2} {R : ι → HalfOpenLatticeBox 3}
    {normal : ι → Fin 3} {own : κ → ι} {start : κ → ℤ} {height : κ → ℕ}
    {B : HalfOpenLatticeBox 2} {lower upper phase : ℤ} {N K M width a gap margin length : ℕ}
    {q : κ → Site 2} {y : κ → ℤ} {level spineY : ℤ}
    (S : SelectedPlacement J T R normal own start height B lower upper phase
      N K M width a gap margin length q y level spineY)
    (A : HalfOpenLatticeBox 2) (hNest : B.IsNestedIn A)
    (hInset : ∀ j, A.lower j < B.lower j ∧ B.upper j < A.upper j)
    (left right : ℤ) (hInLeft : leftEdge B margin ≤ left) (hInRight : right ≤ rightEdge B margin)
    (hSpan : ∀ i, left ≤ q i 0 ∧ q i 0 + (a : ℤ) ≤ right)
    (hLeft : B.lower 0 < left) (hWidth : left < right)
    (ha : 0 < a) (hMargin : 0 < margin) (hGap : 1 ≤ gap)
    (hLateral : ∀ j, (width : ℤ) + 2 * RodTerminalEscapes.radius N K M width a gap margin < B.upper j - B.lower j)
    (hBackboneRoom : ∀ j, 2 * reach (N + 1) 1 (selectedHullBound N K M width a gap margin) 1 0 + 1 ≤ B.upper j - B.lower j)
    (hIJ : I ⊆ J)
    (hOwn : ∀ i r, r ∈ I → r = own i →
      (R r).upper 0 ≤ start i ∨ start i + (height i : ℤ) ≤ (R r).lower 0)
    (hProducerInside : ∀ r ∈ I, (RodPrivateColumns.transverse (R r)).IsNestedIn A)
    (hProducerPositive : ∀ r ∈ I, ∀ j : Fin 2, (R r).lower j.succ < (R r).upper j.succ)
    (hProducerNonspan : ∀ r ∈ I, ∀ j : Fin 2,
      A.lower j < (R r).lower j.succ ∨ (R r).upper j.succ < A.upper j)
    (hProducerPair : (I : Set ι).Pairwise fun r s => (R r).SeparatedBy (R s) 1) :
    ∀ z, RegionPathConnected LatticeUnitAdjacent
      (A.cells \ {p | liftSite z p ∈ arena a T q y start height level length left right spineY ∪ I.biUnion (fun r => (R r).finsetCells)}) ∧
      (A.cells \ {p | liftSite z p ∈ arena a T q y start height level length left right spineY ∪ I.biUnion (fun r => (R r).finsetCells)}).Nonempty := by
  classical
  have hGeometry := S.all_slices_connected_outer_base_edges A hNest hInset left right hInLeft hInRight
    hSpan hLeft hWidth ha hMargin hGap hLateral hBackboneRoom
  intro z
  let active := I.filter fun r => (R r).lower 0 ≤ z ∧ z < (R r).upper 0
  let Q := fun r => RodPrivateColumns.transverse (R r)
  let removed := {p | liftSite z p ∈ arena a T q y start height level length left right spineY}
  have hRead : {p | liftSite z p ∈ arena a T q y start height level length left right spineY ∪ I.biUnion (fun r => (R r).finsetCells)} =
      removed ∪ {p | ∃ r ∈ active, p ∈ (Q r).cells} := by
    ext p
    constructor
    · intro h
      rcases Finset.mem_union.mp h with hh | hh
      · exact Or.inl hh
      · obtain ⟨r, hr, hp⟩ := Finset.mem_biUnion.mp hh
        obtain ⟨hl, hh, hq⟩ := (mem_liftSite_box _ _ _).mp hp
        exact Or.inr ⟨r, Finset.mem_filter.mpr ⟨hr, hl, hh⟩, hq⟩
    · rintro (hh | ⟨r, hr, hp⟩)
      · exact Finset.mem_union_left _ hh
      · obtain ⟨hr, hz⟩ := Finset.mem_filter.mp hr
        exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨r, hr, (mem_liftSite_box _ _ _).mpr ⟨hz.1, hz.2, hp⟩⟩)
  rw [hRead]
  apply remove_clipped_boxes_connected_nonempty A removed active Q (hGeometry z).1 (hGeometry z).2
  · intro r hr
    exact hProducerInside r (Finset.mem_filter.mp hr).1
  · intro r hr
    exact hProducerPositive r (Finset.mem_filter.mp hr).1
  · intro r hr
    exact ⟨0, 1, by decide, hProducerNonspan r (Finset.mem_filter.mp hr).1 0,
      hProducerNonspan r (Finset.mem_filter.mp hr).1 1⟩
  · intro r hr s hs hrs
    have hR := Finset.mem_filter.mp hr
    have hS := Finset.mem_filter.mp hs
    exact projected_separation_of_common_normal (R r) (R s) 1 z (by decide) hR.2 hS.2 (hProducerPair hR.1 hS.1 hrs)
  · intro r hr
    have hR := Finset.mem_filter.mp hr
    apply (S.registered_rib_collar_avoids_slice hGap hIJ hOwn z r hR.1 hR.2).mono
    · intro p hp j
      have hj := hp j
      change max (A.lower j) ((Q r).lower j - 1) ≤ p j ∧
        p j < min (A.upper j) ((Q r).upper j + 1) at hj
      exact ⟨(le_max_right _ _).trans hj.1, hj.2.trans_le (min_le_right _ _)⟩
    · intro p hp
      exact arena_edges_mono a T q y start height level length spineY (leftEdge B margin) (rightEdge B margin)
        left right hInLeft hInRight hp

end ContinuousRectangleTilings.PrivateWrapper
