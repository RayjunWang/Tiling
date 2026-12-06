import Theorems.RectangleTilingsPrivateCollectorSliceExterior
import Theorems.RectangleTilingsInteriorBoxRemoval
import Theorems.RectangleTilingsActualSparsePacketFragments

/-! All literal normal slices remain connected and nonempty after adding
fixed cap ribs from the selected registry. An own rib may touch its source
at the producer face; the half-open normal intervals prevent overlap. -/

set_option autoImplicit false
set_option maxHeartbeats 6500000
noncomputable section

namespace ContinuousRectangleTilings

open TerminalEscapes SparseDetours

theorem projected_separation_of_common_normal (A B : HalfOpenLatticeBox 3) (gap z : ℤ)
    (hGap : 0 ≤ gap) (hA : A.lower 0 ≤ z ∧ z < A.upper 0)
    (hB : B.lower 0 ≤ z ∧ z < B.upper 0) (hSep : A.SeparatedBy B gap) :
    (RodPrivateColumns.transverse A).SeparatedBy (RodPrivateColumns.transverse B) gap := by
  obtain ⟨j, hj⟩ := hSep
  refine Fin.cases ?_ (fun k hk => ⟨k, hk⟩) j hj
  intro hn
  rcases hn with hn | hn <;> omega

theorem collar_avoids_separated_box_slice (R F : HalfOpenLatticeBox 3) (gap z : ℤ)
    (hGap : 1 ≤ gap) (hR : R.lower 0 ≤ z ∧ z < R.upper 0) (hSep : F.SeparatedBy R gap) :
    Disjoint (TerminalEscapes.columnCollarOuter (RodPrivateColumns.transverse R)).cells
      {p | liftSite z p ∈ F.finsetCells} := by
  apply Set.disjoint_left.mpr
  intro p hp hf
  have hNormal : F.lower 0 ≤ z ∧ z < F.upper 0 := by
    simpa only [liftSite, Fin.cons_zero] using ((F.mem_finsetCells_iff _).mp hf) 0
  have hProj := projected_separation_of_common_normal F R gap z (by omega) hNormal hR hSep
  obtain ⟨j, hj⟩ := hProj.weaken_gap hGap
  have hReverse : (RodPrivateColumns.transverse R).SeparatedBy (RodPrivateColumns.transverse F) 1 :=
    ⟨j, hj.elim Or.inr Or.inl⟩
  apply Set.disjoint_left.mp (TerminalEscapes.column_collar_avoids _ _ hReverse) hp
  intro k
  simpa only [RodPrivateColumns.transverse, liftSite, Fin.cons_succ] using ((F.mem_finsetCells_iff _).mp hf) k.succ

theorem mem_liftSite_box (R : HalfOpenLatticeBox 3) (z : ℤ) (p : Site 2) :
    liftSite z p ∈ R.finsetCells ↔ R.lower 0 ≤ z ∧ z < R.upper 0 ∧ p ∈ (RodPrivateColumns.transverse R).cells := by
  rw [HalfOpenLatticeBox.mem_finsetCells_iff]
  constructor
  · intro h
    exact ⟨(h 0).1, (h 0).2, fun j => h j.succ⟩
  · rintro ⟨hl, hh, hp⟩ j
    exact Fin.cases ⟨hl, hh⟩ (fun k => hp k) j

namespace PrivateWrapper

theorem SelectedPlacement.registered_rib_collar_avoids_slice {κ ι : Type} [Fintype κ]
    {J I : Finset ι} {T : κ → HalfOpenLatticeBox 2} {R : ι → HalfOpenLatticeBox 3}
    {normal : ι → Fin 3} {own : κ → ι} {start : κ → ℤ} {height : κ → ℕ}
    {B : HalfOpenLatticeBox 2} {lower upper phase : ℤ} {N K M width a gap margin length : ℕ}
    {q : κ → Site 2} {y : κ → ℤ} {level spineY : ℤ}
    (S : SelectedPlacement J T R normal own start height B lower upper phase
      N K M width a gap margin length q y level spineY)
    (hGap : 1 ≤ gap) (hIJ : I ⊆ J)
    (hOwn : ∀ i r, r ∈ I → r = own i →
      (R r).upper 0 ≤ start i ∨ start i + (height i : ℤ) ≤ (R r).lower 0)
    (z : ℤ) (r : ι) (hr : r ∈ I) (hActive : (R r).lower 0 ≤ z ∧ z < (R r).upper 0) :
    Disjoint (TerminalEscapes.columnCollarOuter (RodPrivateColumns.transverse (R r))).cells
      {p | liftSite z p ∈ arena a T q y start height level length (leftEdge B margin) (rightEdge B margin) spineY} := by
  classical
  have hGapInt : (1 : ℤ) ≤ gap := Int.ofNat_le.mpr hGap
  apply Set.disjoint_left.mpr
  intro p hp hu
  rw [arena_eq a T q y start height level length (leftEdge B margin) (rightEdge B margin) spineY
    (fun i j => (S.sourceInside i j).2.1) S.sourceX] at hu
  rcases Finset.mem_union.mp hu with hCore | hNative
  · obtain ⟨v, _, hv⟩ := Finset.mem_biUnion.mp hCore
    have hSep : (coreCell a q start height level length (leftEdge B margin) (rightEdge B margin) spineY v).SeparatedBy (R r) gap := by
      cases v with
      | inl i => exact S.native.columnRod i (Finset.mem_univ _) r (hIJ hr) _ _
      | inr v =>
        cases v with
        | inl i => exact S.stemsProtected i r (hIJ hr)
        | inr u => exact S.spineProtected r (hIJ hr)
    exact Set.disjoint_left.mp (collar_avoids_separated_box_slice _ _ gap z hGapInt hActive hSep) hp hv
  · obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hNative
    by_cases he : r = own i
    · have hNorm := ((mem_tailPrismCells _ _ _ (liftSite z p)).mp hi)
      have hl : start i ≤ z := hNorm.1
      have hh : z < start i + (height i : ℤ) := hNorm.2.1
      rcases hOwn i r hr he with hs | hs <;> omega
    · obtain ⟨k, hk⟩ := localArena_mem_piece a T q y start height i hi
      have hSep := S.native.localProtected i (Finset.mem_univ _) r (hIJ hr) he k
      exact Set.disjoint_left.mp (collar_avoids_separated_box_slice _ _ gap z hGapInt hActive hSep) hp hk

theorem SelectedPlacement.all_slices_with_registered_ribs_edges {κ ι : Type} [Fintype κ]
    {J I : Finset ι} {T : κ → HalfOpenLatticeBox 2} {R : ι → HalfOpenLatticeBox 3}
    {normal : ι → Fin 3} {own : κ → ι} {start : κ → ℤ} {height : κ → ℕ}
    {B : HalfOpenLatticeBox 2} {lower upper phase : ℤ} {N K M width a gap margin length : ℕ}
    {q : κ → Site 2} {y : κ → ℤ} {level spineY : ℤ}
    (S : SelectedPlacement J T R normal own start height B lower upper phase
      N K M width a gap margin length q y level spineY)
    (left right : ℤ) (hInLeft : leftEdge B margin ≤ left) (hInRight : right ≤ rightEdge B margin)
    (hSpan : ∀ i, left ≤ q i 0 ∧ q i 0 + (a : ℤ) ≤ right)
    (hLeft : B.lower 0 < left) (hWidth : left < right)
    (ha : 0 < a) (hMargin : 0 < margin) (hGap : 1 ≤ gap)
    (hLateral : ∀ j, (width : ℤ) + 2 * RodTerminalEscapes.radius N K M width a gap margin < B.upper j - B.lower j)
    (hBackboneRoom : ∀ j, 2 * SparseDetours.reach (N + 1) 1 (selectedHullBound N K M width a gap margin) 1 0 + 1 ≤ B.upper j - B.lower j)
    (hIJ : I ⊆ J)
    (hOwn : ∀ i r, r ∈ I → r = own i →
      (R r).upper 0 ≤ start i ∨ start i + (height i : ℤ) ≤ (R r).lower 0)
    (hRibInside : ∀ r ∈ I, ∀ j : Fin 2, B.lower j < (R r).lower j.succ ∧ (R r).upper j.succ < B.upper j)
    (hRibPositive : ∀ r ∈ I, ∀ j : Fin 2, (R r).lower j.succ < (R r).upper j.succ)
    (hRibPair : (I : Set ι).Pairwise fun r s => (R r).SeparatedBy (R s) 1) :
    ∀ z, RegionPathConnected LatticeUnitAdjacent
      (B.cells \ {p | liftSite z p ∈ arena a T q y start height level length left right spineY ∪ I.biUnion (fun r => (R r).finsetCells)}) ∧
      (B.cells \ {p | liftSite z p ∈ arena a T q y start height level length left right spineY ∪ I.biUnion (fun r => (R r).finsetCells)}).Nonempty := by
  classical
  obtain ⟨backbone, hb, hGeometry⟩ := S.all_slices_geometry_edges left right hSpan hLeft hWidth ha hMargin hGap hLateral hBackboneRoom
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
  apply remove_interior_boxes_connected_nonempty B removed active Q (hGeometry z).2.1 (hGeometry z).2.2
  · intro r hr
    exact hRibInside r (Finset.mem_filter.mp hr).1
  · intro r hr
    exact hRibPositive r (Finset.mem_filter.mp hr).1
  · intro r hr s hs hrs
    have hR := Finset.mem_filter.mp hr
    have hS := Finset.mem_filter.mp hs
    exact projected_separation_of_common_normal (R r) (R s) 1 z (by decide) hR.2 hS.2 (hRibPair hR.1 hS.1 hrs)
  · intro r hr
    have hR := Finset.mem_filter.mp hr
    apply (S.registered_rib_collar_avoids_slice hGap hIJ hOwn z r hR.1 hR.2).mono_right
    intro p hp
    exact arena_edges_mono a T q y start height level length spineY (leftEdge B margin) (rightEdge B margin)
      left right hInLeft hInRight hp

end PrivateWrapper
end ContinuousRectangleTilings
