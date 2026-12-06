import Theorems.RectangleTilingsArrayMovieReflection
import Theorems.RectangleTilingsOutsideCellParkingMask
import Theorems.RectangleTilingsCausalHoldingRoomCatalogue

/-! Read a checked ordinary birth stage on its literal inward clock and
retain the birth heights of precisely its actual array carriers. -/

set_option autoImplicit false
set_option maxHeartbeats 6900000
noncomputable section

namespace ContinuousRectangleTilings.ProjectedArray

open scoped Classical

variable {P : Finset (Box 4)} {movie : Fin 4} {scale : ℕ} {base : Finset (Site 3)}

theorem PositiveArrayStage.replace_heights_of_present_keys
    {input output left right : ArrayBoundary P movie scale} {reserve : Finset (Site 4)}
    {start : ℤ} {height : ℕ} (S : PositiveArrayStage base input output reserve start height)
    (hL : left.carriers = input.carriers) (hR : right.carriers = output.carriers)
    (hLH : ∀ p ∈ left.carriers, left.height p = input.height p)
    (hRH : ∀ p ∈ right.carriers, right.height p = output.height p) :
    PositiveArrayStage base left right reserve start height := by
  have hBelow : left.below start = input.below start := by
    unfold ArrayBoundary.below arrayInputPrefix
    apply Finset.biUnion_congr hL
    intro p hp
    have he : left.atom p = input.atom p := by
      unfold ArrayBoundary.atom
      rw [hLH p hp]
    rw [he]
  have hAbove : right.above start height = output.above start height := by
    unfold ArrayBoundary.above arrayOutputTail
    apply Finset.biUnion_congr hR
    intro p hp
    have he : right.atom p = output.atom p := by
      unfold ArrayBoundary.atom
      rw [hRH p hp]
    rw [he]
  refine ⟨?_, ?_, S.reserveSubset, ?_, ?_, ?_⟩
  · intro p hp
    have hf := S.inputFits p (hL ▸ hp)
    exact ⟨(hLH p hp).trans_le hf.1, hf.2⟩
  · intro p hp
    have hf := S.outputFits p (hR ▸ hp)
    exact ⟨(hRH p hp).trans_le hf.1, hf.2⟩
  · rw [hBelow, hAbove]
    exact S.boundaryDisjoint
  · rw [hBelow, hAbove]
    exact S.reserveDisjoint
  · rw [hBelow, hAbove]
    exact S.positive

theorem PositiveArrayStage.inward_of_backward_birth (V : EventInterval)
    (physical ports : Finset (Site 4)) (stationary : Finset (Site 3))
    (born : ArrayBoundary P movie scale) (hBorn : ∀ p ∈ born.carriers, born.height p ≤ V.width)
    (hStage : PositiveArrayStage base (born.reflectHeight V.width) (ArrayBoundary.empty P movie scale)
      (((physical ∩ extrudedRegion movie V.lower V.width base) ∪
        extrudedRegion movie V.lower V.width stationary) ∪ ports) V.lower V.width) :
    let W := V.movieOriented false
    PositiveArrayStage base (ArrayBoundary.empty P movie scale) born
      (((reflectRegion movie 0 physical ∩ extrudedRegion movie W.lower W.width base) ∪
        extrudedRegion movie W.lower W.width stationary) ∪ reflectRegion movie 0 ports) W.lower W.width := by
  intro W
  have hWidth : W.width = V.width := V.movieOriented_width false
  have hStart : 0 - (V.lower + (V.width : ℤ)) = W.lower := by
    have h := V.width_cast
    change 0 - (V.lower + (V.width : ℤ)) = -V.upper
    omega
  have h := (hStage.reflect 0).replace_heights_of_present_keys
    (left := ArrayBoundary.empty P movie scale) (right := born) rfl rfl
    (fun p hp => (Finset.notMem_empty p hp).elim)
    (fun p hp => (Nat.sub_sub_self (hBorn p hp)).symm)
  have hInter (R T : Finset (Site 4)) : reflectRegion movie 0 (R ∩ T) =
      reflectRegion movie 0 R ∩ reflectRegion movie 0 T := by
    ext u
    simp only [mem_reflectRegion, Finset.mem_inter]
  rw [reflectRegion_union, reflectRegion_union, hInter, reflectRegion_movie_extruded,
    reflectRegion_movie_extruded, hStart] at h
  simpa only [hWidth] using h

theorem CausalHoldingRoomCatalogue.birth_height_strict
    {M : ℕ+} {events mesh gap : ℕ} {B : MovieEndpointTag M events → HalfOpenLatticeBox 3}
    {born : ArrayBoundary P movie scale} (R : CausalHoldingRoomCatalogue B mesh gap born)
    (V : EventInterval) (cut : R.Slot → ℤ)
    (hBirth : ∀ z p, p ∈ (R.template z).carriers → born.height p = (cut z - V.lower).toNat)
    (hCut : ∀ z, cut z < V.upper) (hPositive : 0 < V.width) :
    ∀ p ∈ born.carriers, born.height p < V.width := by
  intro p hp
  rw [R.covers] at hp
  obtain ⟨z, _, hz⟩ := Finset.mem_biUnion.mp hp
  rw [hBirth z p hz]
  have ht := hCut z
  have hw := V.width_cast
  have ha := Int.natCast_pos.mpr hPositive
  omega

end ContinuousRectangleTilings.ProjectedArray
