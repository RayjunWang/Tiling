import Theorems.RectangleTilingsCollectorBoundaryBackbone
import Theorems.RectangleTilingsAmbientCoreConnectivity
import Theorems.RectangleTilingsPrivateCollectorSliceExterior

/-! Extend a private collector built on an aligned inner base to the
actual ambient lateral box, without aligning either physical wall. -/

set_option autoImplicit false
set_option maxHeartbeats 4000000
noncomputable section

namespace ContinuousRectangleTilings.PrivateWrapper

open TerminalEscapes SparseDetours

variable {κ ι : Type} [Fintype κ]
  {J : Finset ι} {T : κ → HalfOpenLatticeBox 2} {R : ι → HalfOpenLatticeBox 3}
  {normal : ι → Fin 3} {own : κ → ι} {start : κ → ℤ} {height : κ → ℕ}
  {B : HalfOpenLatticeBox 2} {lower upper phase : ℤ} {N K M width a gap margin length : ℕ}
  {q : κ → Site 2} {y : κ → ℤ} {level spineY : ℤ}

theorem SelectedPlacement.arena_slice_inside_base
    (S : SelectedPlacement J T R normal own start height B lower upper phase
      N K M width a gap margin length q y level spineY)
    (left right : ℤ) (hLeft : B.lower 0 ≤ left) (hRight : right ≤ B.upper 0) (z : ℤ) :
    {p | liftSite z p ∈ arena a T q y start height level length left right spineY} ⊆ B.cells := by
  have hQ (i : κ) (j : Fin 2) : B.lower j ≤ q i j ∧ q i j + (a : ℤ) ≤ B.upper j := by
    have hh := S.native.columns i (Finset.mem_univ _) j
    omega
  have hSpine : B.lower 1 ≤ spineY ∧ spineY + (a : ℤ) ≤ B.upper 1 := by
    have hl := S.spineLower
    have hu := S.spineUpper
    omega
  intro p hp
  rw [arena_eq a T q y start height level length left right spineY
    (fun i j => (S.sourceInside i j).2.1) S.sourceX] at hp
  rcases Finset.mem_union.mp hp with hCore | hLocal
  · obtain ⟨v, _, hv⟩ := Finset.mem_biUnion.mp hCore
    cases v with
    | inl i =>
      have hh := ((tailPrismBox_slice _ _ _ _ _).mp hv).2.2
      have hP := ((square a (q i)).mem_finsetCells_iff _).mp hh
      intro j
      exact ⟨(hQ i j).1.trans (hP j).1, (hP j).2.trans_le (hQ i j).2⟩
    | inr v =>
      cases v with
      | inl i =>
        have hh := ((tailPrismBox_slice _ _ _ _ _).mp hv).2.2
        have hP := ((PrivateColumnComb.stem a (q i) spineY).mem_finsetCells_iff _).mp hh
        intro j
        fin_cases j
        · have hx := PrivateColumnComb.stem_xbounds a (q i) spineY p hh
          exact ⟨(hQ i 0).1.trans hx.1, hx.2.trans_le (hQ i 0).2⟩
        · have hy := hP 1
          change B.lower 1 ≤ p 1 ∧ p 1 < B.upper 1
          by_cases h : q i 1 + (a : ℤ) ≤ spineY
          · simp only [PrivateColumnComb.stem, if_pos h, TerminalEscapePartition.rectangle,
              Matrix.cons_val_one, Matrix.cons_val_zero] at hy
            have hq := hQ i 1
            omega
          · simp only [PrivateColumnComb.stem, if_neg h, TerminalEscapePartition.rectangle,
              Matrix.cons_val_one, Matrix.cons_val_zero] at hy
            have hq := hQ i 1
            omega
      | inr v =>
        have hh := ((tailPrismBox_slice _ _ _ _ _).mp hv).2.2
        have hP := ((PrivateColumnComb.spine a left right spineY).mem_finsetCells_iff _).mp hh
        intro j
        fin_cases j
        · exact ⟨hLeft.trans (hP 0).1, (hP 0).2.trans_le hRight⟩
        · exact ⟨hSpine.1.trans (hP 1).1, (hP 1).2.trans_le hSpine.2⟩
  · obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hLocal
    obtain ⟨k, hk⟩ := localArena_mem_piece a T q y start height i hi
    have hp := ((tailPrismBox_slice _ _ _ _ _).mp hk).2.2
    have hP := ((piece a (T i) (q i) (y i) k).mem_finsetCells_iff _).mp hp
    intro j
    have hb := S.native.escape.inside i (Finset.mem_univ _) k j
    exact ⟨hb.1.trans (hP j).1, (hP j).2.trans_le hb.2⟩

theorem SelectedPlacement.all_slices_connected_outer_base_edges
    (S : SelectedPlacement J T R normal own start height B lower upper phase
      N K M width a gap margin length q y level spineY)
    (A : HalfOpenLatticeBox 2) (hNest : B.IsNestedIn A)
    (hInset : ∀ j, A.lower j < B.lower j ∧ B.upper j < A.upper j)
    (left right : ℤ) (_hInLeft : leftEdge B margin ≤ left) (hInRight : right ≤ rightEdge B margin)
    (hSpan : ∀ i, left ≤ q i 0 ∧ q i 0 + (a : ℤ) ≤ right)
    (hLeft : B.lower 0 < left) (hWidth : left < right)
    (ha : 0 < a) (hMargin : 0 < margin) (hGap : 1 ≤ gap)
    (hLateral : ∀ j, (width : ℤ) + 2 * RodTerminalEscapes.radius N K M width a gap margin < B.upper j - B.lower j)
    (hBackboneRoom : ∀ j, 2 * reach (N + 1) 1 (selectedHullBound N K M width a gap margin) 1 0 + 1 ≤ B.upper j - B.lower j) :
    ∀ z, RegionPathConnected LatticeUnitAdjacent
      (A.cells \ {p | liftSite z p ∈ arena a T q y start height level length left right spineY}) ∧
      (A.cells \ {p | liftSite z p ∈ arena a T q y start height level length left right spineY}).Nonempty := by
  have hBasePos (j : Fin 2) : B.lower j < B.upper j := by
    have hh := hBackboneRoom j
    have hr := reach_nonneg (N + 1) 1 (selectedHullBound N K M width a gap margin) 1 0 (by decide)
    omega
  have hColumns (i : κ) : B.lower 0 < q i 0 := by
    have hh := S.native.columns i (Finset.mem_univ _) 0
    have hm := Int.natCast_pos.mpr hMargin
    omega
  obtain ⟨p, hp, hFace, hFree⟩ := exists_boundary_backbone a N (selectedHullBound N K M width a gap margin)
    B T q y start height level length left right spineY S.nativeCount
    (by dsimp [selectedHullBound]; omega) (fun i => S.hull_width_bound i 1)
    (fun i j => (S.sourceInside i j).2.1) S.sourceX (hBasePos 0) hColumns hLeft (hBackboneRoom 1)
  have hL : B.lower 0 ≤ left := hLeft.le
  have hR : right ≤ B.upper 0 := by have hm : (0 : ℤ) ≤ margin := Int.natCast_nonneg _; dsimp [rightEdge] at hInRight; omega
  intro z
  exact ambient_exterior_connected_of_core A B _ hNest hBasePos hInset
    (S.arena_slice_inside_base left right hL hR z)
    (S.all_slices_connected_edges left right hSpan hLeft hWidth ha hMargin hGap hLateral z)
    p ⟨hp, hFree z⟩ hFace

end ContinuousRectangleTilings.PrivateWrapper
