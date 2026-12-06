import Theorems.RectangleTilingsBoundaryRecoderBridgePads
import Theorems.RectangleTilingsBoundaryRetainingFamilies

/-! Fill the actual recoding window while leaving exactly its original
boundary clips reserved. Auxiliary outside clips are removed by the
literal window restriction and lie outside every restored region. -/

set_option autoImplicit false
set_option maxHeartbeats 4400000

namespace ContinuousRectangleTilings.StraightMovieBridge

open ProjectedArray
open scoped Classical

variable {P : Finset (Box 4)} {M : ℕ+} {movie : Fin 4}
  {W : EventInterval} {pad terminalMax slotWidth : ℕ} {ι κ : Type}

theorem finish_boundaryRecoder_of_actual_pads_core
    (D : BoundaryRecoderChronology M W pad terminalMax slotWidth)
    (free : Finset (Site 3))
    (J : Finset ι) (X : ι → StraightMovieBridge M movie)
    (K : Finset κ) (Y : κ → StraightMovieBridge M movie)
    (hX : ∀ p ∈ J, (X p).cut = W.lower ∧
      W.lower + (pad : ℤ) ≤ (X p).arrival ∧
      (X p).arrival + ((X p).arrivalWidth : ℤ) ≤ W.upper - (D.rear : ℤ))
    (hY : ∀ q ∈ K, W.lower + (pad : ℤ) ≤ (Y q).outgoing.start ∧
      (Y q).cut ≤ W.upper - (D.rear : ℤ) ∧ (Y q).arrival = W.upper)
    (hFreeL : ∀ p ∈ J, (X p).outgoing.footprint.finsetCells ⊆ free)
    (hFreeR : ∀ q ∈ K, (Y q).outgoing.footprint.finsetCells ⊆ free)
    (boundary gaps : Finset (Site 4)) :
    let bridges := (J.biUnion fun p => (X p).cells) ∪ (K.biUnion fun p => (Y p).cells)
    let left := J.biUnion fun p => (X p).outgoing.footprint.finsetCells
    let right := K.biUnion fun p => (Y p).outgoing.footprint.finsetCells
    bridges.filter (fun u => W.lower ≤ u movie ∧ u movie < W.upper) = boundary ∪ gaps →
    Disjoint boundary gaps →
    FiniteRegionTiling P gaps →
    FiniteRegionTiling P (extrudedRegion movie W.lower pad (free \ left)) →
    FiniteRegionTiling P (extrudedRegion movie (W.upper - (D.rear : ℤ)) D.rear (free \ right)) →
    FiniteRegionTiling P (extrudedRegion movie (W.lower + (pad : ℤ)) D.core.height free \ bridges) →
    FiniteRegionTiling P (extrudedRegion movie W.lower W.width free \ boundary) := by
  intro bridges left right hRead hApart hGap hLeft hRight hCenter
  obtain ⟨hLeftRead, hRightRead⟩ := boundaryRecoder_bridgePads D J X K Y hX hY
  have hCore := D.core.height_cast
  have hEnd : W.lower + (pad : ℤ) + (D.core.height : ℤ) = W.upper - (D.rear : ℤ) := by omega
  have hLength : pad + D.core.height + D.rear = W.width := by
    have hW := W.width_cast
    omega
  let slabL := extrudedRegion movie W.lower pad free
  let slabC := extrudedRegion movie (W.lower + (pad : ℤ)) D.core.height free
  let slabR := extrudedRegion movie (W.upper - (D.rear : ℤ)) D.rear free
  have hLeftTile : FiniteRegionTiling P (slabL \ bridges) := by
    have he : slabL \ bridges = extrudedRegion movie W.lower pad (free \ left) := by
      rw [extrudedRegion_sdiff_set, ← hLeftRead]
      ext u
      simp only [slabL, Finset.mem_sdiff, Finset.mem_filter, mem_extrudedRegion]
      tauto
    exact he.symm ▸ hLeft
  have hRightTile : FiniteRegionTiling P (slabR \ bridges) := by
    have he : slabR \ bridges = extrudedRegion movie (W.upper - (D.rear : ℤ)) D.rear (free \ right) := by
      rw [extrudedRegion_sdiff_set, ← hRightRead]
      ext u
      have hr : W.upper - (D.rear : ℤ) + (D.rear : ℤ) = W.upper := by ring
      simp only [slabR, Finset.mem_sdiff, Finset.mem_filter, mem_extrudedRegion, hr]
      tauto
    exact he.symm ▸ hRight
  obtain ⟨hSepLC, hCovLC⟩ := extrudedRegion_append movie free W.lower pad D.core.height
  have hEnd' : W.lower + ((pad + D.core.height : ℕ) : ℤ) = W.upper - (D.rear : ℤ) := by
    rw [Nat.cast_add]
    omega
  obtain ⟨hSepR, hCovR⟩ := extrudedRegion_append movie free W.lower (pad + D.core.height) D.rear
  rw [hEnd', hLength] at hCovR
  rw [hEnd'] at hSepR
  have hAll : FiniteRegionTiling P (extrudedRegion movie W.lower W.width free \ bridges) := by
    have hw := (hLeftTile.union hCenter (hSepLC.mono Finset.sdiff_subset Finset.sdiff_subset)).union
      hRightTile (by
        have hh : (slabL \ bridges) ∪ (slabC \ bridges) ⊆
            extrudedRegion movie W.lower (pad + D.core.height) free := by
          rw [← hCovLC]
          exact Finset.union_subset (Finset.sdiff_subset.trans Finset.subset_union_left)
            (Finset.sdiff_subset.trans Finset.subset_union_right)
        exact hSepR.mono hh Finset.sdiff_subset)
    have hEq : ((slabL \ bridges) ∪ (slabC \ bridges)) ∪ (slabR \ bridges) =
        extrudedRegion movie W.lower W.width free \ bridges := by
      rw [← hCovR, ← hCovLC]
      ext u
      simp only [Finset.mem_union, Finset.mem_sdiff]
      tauto
    exact hEq ▸ hw
  let clipped := bridges.filter (fun u => W.lower ≤ u movie ∧ u movie < W.upper)
  have hClipped : clipped ⊆ extrudedRegion movie W.lower W.width free := by
    intro u hu
    obtain ⟨h, hl, hr⟩ := Finset.mem_filter.mp hu
    apply (mem_extrudedRegion _ _ _ _ _).mpr
    refine ⟨hl, by rw [W.width_cast]; omega, ?_⟩
    rcases Finset.mem_union.mp h with h | h
    · obtain ⟨p, hp, hx⟩ := Finset.mem_biUnion.mp h
      exact hFreeL p hp (((X p).mem_cells_iff_interval u).mp hx).2.2
    · obtain ⟨q, hq, hy⟩ := Finset.mem_biUnion.mp h
      exact hFreeR q hq (((Y q).mem_cells_iff_interval u).mp hy).2.2
  have hTrim : extrudedRegion movie W.lower W.width free \ bridges =
      extrudedRegion movie W.lower W.width free \ clipped := by
    have hW := W.width_cast
    ext u
    have hh : u ∈ extrudedRegion movie W.lower W.width free →
        W.lower ≤ u movie ∧ u movie < W.upper := by
      intro hu
      have h := (mem_extrudedRegion _ _ _ _ _).mp hu
      exact ⟨h.1, by omega⟩
    simp only [clipped, Finset.mem_sdiff, Finset.mem_filter]
    tauto
  have hShell : clipped \ boundary = gaps := by
    change bridges.filter _ \ boundary = gaps
    rw [hRead]
    ext u
    have hd : ¬ (u ∈ boundary ∧ u ∈ gaps) := fun h => Finset.disjoint_left.mp hApart h.1 h.2
    simp only [Finset.mem_union, Finset.mem_sdiff]
    tauto
  have hB : boundary ⊆ clipped := by
    rw [show clipped = boundary ∪ gaps from hRead]
    exact Finset.subset_union_left
  exact FiniteRegionTiling.tile_nested_shells hB hClipped (hShell.symm ▸ hGap) (hTrim ▸ hAll)

end ContinuousRectangleTilings.StraightMovieBridge

