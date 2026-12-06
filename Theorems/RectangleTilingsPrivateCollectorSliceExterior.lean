import Theorems.RectangleTilingsSelectedWrapperPhaseSlices
import Theorems.RectangleTilingsPrivateCollectorGridMono

/-! Every literal normal slice of the independently ended collector has
connected planar exterior. A common actual backbone witnesses nonemptiness. -/

set_option autoImplicit false
set_option maxHeartbeats 4600000
noncomputable section

namespace ContinuousRectangleTilings.PrivateWrapper

open TerminalEscapes SparseDetours RodTerminalEscapes PrivateColumnPlacement

variable {κ ι : Type} [Fintype κ]
  {J : Finset ι} {T : κ → HalfOpenLatticeBox 2} {R : ι → HalfOpenLatticeBox 3}
  {normal : ι → Fin 3} {own : κ → ι} {start : κ → ℤ} {height : κ → ℕ}
  {B : HalfOpenLatticeBox 2} {lower upper phase : ℤ} {N K M width a gap margin length : ℕ}
  {q : κ → Site 2} {y : κ → ℤ} {level spineY : ℤ}

theorem SelectedPlacement.all_slices_connected_edges
    (h : SelectedPlacement J T R normal own start height B lower upper phase N K M width a gap margin length q y level spineY)
    (left right : ℤ)
    (hSpan : ∀ i, left ≤ q i 0 ∧ q i 0 + (a : ℤ) ≤ right)
    (hLeft : B.lower 0 < left) (hWidth : left < right)
    (ha : 0 < a) (hMargin : 0 < margin) (hGap : 1 ≤ gap)
    (hLateral : ∀ j, (width : ℤ) + 2 * radius N K M width a gap margin < B.upper j - B.lower j) :
    ∀ z, RegionPathConnected LatticeUnitAdjacent
      (B.cells \ {p | liftSite z p ∈ arena a T q y start height level length left right spineY}) := by
  let D : ℤ := (lookupWidth N (N + K) M width a gap : ℤ) + margin
  let Rnear : ℤ := reach N M a a gap
  have hRad : radius N K M width a gap margin = D + Rnear := rfl
  have hMargin' : (0 : ℤ) < margin := Int.natCast_pos.mpr hMargin
  have hGap' : (1 : ℤ) ≤ gap := Int.ofNat_le.mpr hGap
  have hOrd (i : κ) (j : Fin 2) := (h.sourceInside i j).2.1
  have hQInside (i : κ) (j : Fin 2) : B.lower j < q i j ∧ q i j + (a : ℤ) < B.upper j := by
    have hh := h.native.columns i (Finset.mem_univ _) j
    constructor <;> omega
  have hyInside (i : κ) : B.lower 1 ≤ y i ∧ y i + (a : ℤ) ≤ B.upper 1 := by
    have hh := h.native.escape.inside i (Finset.mem_univ _) 1 1
    exact hh
  have hCommon (i : κ) : start i + (height i : ℤ) ≤ level ∨ level + (length : ℤ) ≤ start i := by
    rcases h.commonNative i with hc | hc
    · exact Or.inr (by omega)
    · exact Or.inl (by omega)
  have hY (i : κ) : q i 1 + (a : ℤ) ≤ spineY ∨ spineY + (a : ℤ) ≤ q i 1 := by
    rcases h.spineColumns i with hc | hc
    · exact Or.inl (by omega)
    · exact Or.inr (by omega)
  intro z
  by_cases hOutside : z < level ∨ level + (length : ℤ) ≤ z
  · apply exterior_slice_connected_outside_common a ha B T q y start height level length
      left right spineY z D Rnear (by dsimp [D]; positivity)
      (reach_nonneg _ _ _ _ _ h.periodPositive) h.sourceInside h.sourceFat h.sourceX hQInside hyInside
      (fun i j => (h.native.columns i (Finset.mem_univ _) j).2.2.1)
      (fun i => h.native.escape.near i (Finset.mem_univ _))
    · intro i j
      have hw := h.sourceWidth i j
      have hl := hLateral j
      rw [hRad] at hl
      omega
    · intro i k hik
      obtain ⟨axis, hs | hs⟩ := h.sourceSeparation hik
      · exact ⟨axis, Or.inl (by rw [hRad] at hs; omega)⟩
      · exact ⟨axis, Or.inr (by rw [hRad] at hs; omega)⟩
    · intro i k hik
      refine ⟨0, ?_⟩
      have hh := h.native.columnPair i (Finset.mem_univ _) k (Finset.mem_univ _) hik 0
      change q i 0 + (a : ℤ) + 1 ≤ q k 0 ∨ q k 0 + (a : ℤ) + 1 ≤ q i 0
      rcases hh with hh | hh
      · exact Or.inl (by omega)
      · exact Or.inr (by omega)
    · intro i k hik j
      obtain ⟨axis, hs | hs⟩ := h.native.escape.foreign i (Finset.mem_univ _) j k (Finset.mem_univ _) (Ne.symm hik)
      · exact ⟨axis, Or.inl (by omega)⟩
      · exact ⟨axis, Or.inr (by omega)⟩
    · exact hOutside
  · have hz : level ≤ z ∧ z < level + (length : ℤ) := by omega
    apply exterior_slice_connected_in_common a ha B T q y start height level length left
      right spineY z hz hOrd h.sourceX hCommon hSpan hY
    · exact hLeft
    · exact hWidth
    · exact fun i => hQInside i 1
    · have hl := h.spineLower
      have hu := h.spineUpper
      constructor <;> omega


theorem SelectedPlacement.all_slices_geometry_edges
    (h : SelectedPlacement J T R normal own start height B lower upper phase N K M width a gap margin length q y level spineY)
    (left right : ℤ) (hSpan : ∀ i, left ≤ q i 0 ∧ q i 0 + (a : ℤ) ≤ right)
    (hLeft : B.lower 0 < left) (hWidth : left < right)
    (ha : 0 < a) (hMargin : 0 < margin) (hGap : 1 ≤ gap)
    (hLateral : ∀ j, (width : ℤ) + 2 * radius N K M width a gap margin < B.upper j - B.lower j)
    (hBackboneRoom : ∀ j, 2 * reach (N + 1) 1 (selectedHullBound N K M width a gap margin) 1 0 + 1 ≤ B.upper j - B.lower j) :
    ∃ backbone ∈ B.cells, ∀ z : ℤ,
      liftSite z backbone ∉ arena a T q y start height level length left right spineY ∧
      RegionPathConnected LatticeUnitAdjacent
        (B.cells \ {p | liftSite z p ∈ arena a T q y start height level length left right spineY}) ∧
      (B.cells \ {p | liftSite z p ∈ arena a T q y start height level length left right spineY}).Nonempty := by
  have hOrd (i : κ) (j : Fin 2) := (h.sourceInside i j).2.1
  have haBound : a ≤ selectedHullBound N K M width a gap margin := by dsimp [selectedHullBound]; omega
  obtain ⟨backbone, hb, hFree⟩ := exists_normal_backbone a N (selectedHullBound N K M width a gap margin)
    B T q y start height level length left right spineY h.nativeCount haBound
    (fun i => h.hull_width_bound i 1) hOrd h.sourceX hBackboneRoom
  refine ⟨backbone, hb, fun z => ⟨hFree z,
    h.all_slices_connected_edges left right hSpan hLeft hWidth ha hMargin hGap hLateral z,
    backbone, hb, hFree z⟩⟩

end ContinuousRectangleTilings.PrivateWrapper

