import Theorems.RectangleTilingsSelectedWrapperPortFamilies
import Theorems.RectangleTilingsMovieSliceConnectivity
import Theorems.RectangleTilingsPrivateWrapperCommonSlice
import Theorems.RectangleTilingsPrivateWrapperSliceExterior
import Theorems.RectangleTilingsPrivateWrapperBackbone

/-! Discover all movie-slice paths and uniform counts from selected placements. -/

set_option autoImplicit false
set_option maxHeartbeats 3000000
noncomputable section

namespace ContinuousRectangleTilings.PrivateWrapper

open TerminalEscapes SparseDetours RodTerminalEscapes PrivateColumnPlacement

def selectedRadiusNat (N K M width a gap margin : ℕ) : ℕ :=
  lookupWidth N (N + K) M width a gap + margin + (reach N M a a gap).toNat

def selectedHullBound (N K M width a gap margin : ℕ) : ℕ :=
  width + a + 2 * selectedRadiusNat N K M width a gap margin

variable {κ ι : Type} [Fintype κ]
  {J : Finset ι} {T : κ → HalfOpenLatticeBox 2} {R : ι → HalfOpenLatticeBox 3}
  {normal : ι → Fin 3} {own : κ → ι} {start : κ → ℤ} {height : κ → ℕ}
  {B : HalfOpenLatticeBox 2} {lower upper phase : ℤ} {N K M width a gap margin length : ℕ}
  {q : κ → Site 2} {y : κ → ℤ} {level spineY : ℤ}

theorem SelectedPlacement.radiusNat_cast
    (h : SelectedPlacement J T R normal own start height B lower upper phase N K M width a gap margin length q y level spineY) :
    (selectedRadiusNat N K M width a gap margin : ℤ) = radius N K M width a gap margin := by
  have hc : ((reach N M a a gap).toNat : ℤ) = reach N M a a gap :=
    Int.toNat_of_nonneg (reach_nonneg _ _ _ _ _ h.periodPositive)
  simp only [selectedRadiusNat, Nat.cast_add, hc, radius]

theorem SelectedPlacement.hull_width_bound
    (h : SelectedPlacement J T R normal own start height B lower upper phase N K M width a gap margin length q y level spineY) :
    ∀ i j, (hull a (T i) (q i) (y i)).upper j - (hull a (T i) (q i) (y i)).lower j ≤
      (selectedHullBound N K M width a gap margin : ℤ) := by
  intro i j
  have hr := hull_local_bound a (T i) (q i) (y i)
    ((lookupWidth N (N + K) M width a gap : ℤ) + margin) (reach N M a a gap)
    (by positivity) (reach_nonneg _ _ _ _ _ h.periodPositive) (h.sourceFat i)
    (fun k => (h.native.columns i (Finset.mem_univ _) k).2.2.1)
    (h.native.escape.near i (Finset.mem_univ _)) j
  have hw := h.sourceWidth i j
  have hc := h.radiusNat_cast
  have hb : (selectedHullBound N K M width a gap margin : ℤ) =
      (width : ℤ) + a + 2 * radius N K M width a gap margin := by
    change (width : ℤ) + a + 2 * (selectedRadiusNat N K M width a gap margin : ℤ) = _
    rw [hc]
  rw [hb]
  dsimp [radius] at *
  omega

/-- Both outside-common and common-spine slices are proved connected
from actual selected positions. No planar or product connectivity is
included in the placement assumptions. -/
theorem SelectedPlacement.all_slices_connected
    (h : SelectedPlacement J T R normal own start height B lower upper phase N K M width a gap margin length q y level spineY)
    (ha : 0 < a) (hMargin : 0 < margin) (hGap : 1 ≤ gap)
    (hLateral : ∀ j, (width : ℤ) + 2 * radius N K M width a gap margin < B.upper j - B.lower j) :
    ∀ z, RegionPathConnected LatticeUnitAdjacent
      (B.cells \ {p | liftSite z p ∈ arena a T q y start height level length (leftEdge B margin) (rightEdge B margin) spineY}) := by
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
  have hSpan (i : κ) : leftEdge B margin ≤ q i 0 ∧ q i 0 + (a : ℤ) ≤ rightEdge B margin := by
    have hh := h.native.columns i (Finset.mem_univ _) 0
    exact ⟨hh.1, by change q i 0 + (a : ℤ) ≤ B.upper 0 - margin; omega⟩
  have hY (i : κ) : q i 1 + (a : ℤ) ≤ spineY ∨ spineY + (a : ℤ) ≤ q i 1 := by
    rcases h.spineColumns i with hc | hc
    · exact Or.inl (by omega)
    · exact Or.inr (by omega)
  intro z
  by_cases hOutside : z < level ∨ level + (length : ℤ) ≤ z
  · apply exterior_slice_connected_outside_common a ha B T q y start height level length
      (leftEdge B margin) (rightEdge B margin) spineY z D Rnear (by dsimp [D]; positivity)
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
    apply exterior_slice_connected_in_common a ha B T q y start height level length (leftEdge B margin)
      (rightEdge B margin) spineY z hz hOrd h.sourceX hCommon hSpan hY
    · change B.lower 0 < B.lower 0 + (margin : ℤ)
      omega
    · have hh := h.columnRoom 0
      have ha' := Int.natCast_pos.mpr ha
      have hn := Int.natCast_nonneg (lookupWidth N (N + K) M width a gap)
      change B.lower 0 + (margin : ℤ) < B.upper 0 - margin
      omega
    · exact fun i => hQInside i 1
    · have hl := h.spineLower
      have hu := h.spineUpper
      constructor <;> omega

/-- The actual unused backbone, all slice paths, full movie-product
connectivity and a uniform cell-count bound are derived together. -/
theorem SelectedPlacement.movie_geometry
    (h : SelectedPlacement J T R normal own start height B lower upper phase N K M width a gap margin length q y level spineY)
    (ha : 0 < a) (hMargin : 0 < margin) (hGap : 1 ≤ gap)
    (hLateral : ∀ j, (width : ℤ) + 2 * radius N K M width a gap margin < B.upper j - B.lower j)
    (hBackboneRoom : ∀ j, 2 * reach (N + 1) 1 (selectedHullBound N K M width a gap margin) 1 0 + 1 ≤ B.upper j - B.lower j)
    (movieStart : ℤ) (movieHeight : ℕ) (hHeight : 0 < movieHeight) :
    RegionPathConnected LatticeUnitAdjacent
      ((tailPrismBox movieStart movieHeight B).cells \
        (arena a T q y start height level length (leftEdge B margin) (rightEdge B margin) spineY : Set (Site 3))) ∧
      ((tailPrismBox movieStart movieHeight B).finsetCells \
        arena a T q y start height level length (leftEdge B margin) (rightEdge B margin) spineY).Nonempty ∧
      Fintype.card (Index a T q y) ≤ 8 * N + 1 := by
  have hOrd (i : κ) (j : Fin 2) := (h.sourceInside i j).2.1
  have haBound : a ≤ selectedHullBound N K M width a gap margin := by dsimp [selectedHullBound]; omega
  obtain ⟨backbone, hb, hFree⟩ := exists_normal_backbone a N (selectedHullBound N K M width a gap margin)
    B T q y start height level length (leftEdge B margin) (rightEdge B margin) spineY h.nativeCount haBound
    (fun i => h.hull_width_bound i 1) hOrd h.sourceX hBackboneRoom
  refine ⟨movie_exterior_connected_of_slices B movieStart movieHeight hHeight _
    (fun z _ _ => h.all_slices_connected ha hMargin hGap hLateral z) backbone hb (fun z _ _ => hFree z),
    movie_exterior_nonempty_of_backbone B movieStart movieHeight hHeight _ backbone hb (hFree movieStart), ?_⟩
  exact (index_card_le a ha T q y).trans (by have hn := h.nativeCount; omega)

end ContinuousRectangleTilings.PrivateWrapper
