import Theorems.RectangleTilingsStationaryDuringBirth
import Theorems.RectangleTilingsExactProtectedArrayMachine

/-! Extend the central positive machine over a simultaneous stationary
exterior while preserving its exact input and output carrier keys. -/

set_option autoImplicit false

namespace ContinuousRectangleTilings.ProjectedArray.PositiveArrayStage

variable {P : Finset (Box 4)} {movie : Fin 4} {scale : ℕ}
  {base room : Finset (Site 3)} {A B : ArrayBoundary P movie scale}
  {channels exterior : Finset (Site 4)} {start : ℤ} {height : ℕ}

/-- The exterior is the physical slab with the machine room held out.
Once tiled, its open channels are added to the machine's literal ports. -/
theorem extend_to_exterior
    (S : PositiveArrayStage room A B channels start height) (hRoom : room ⊆ base)
    (hExterior : exterior ⊆ extrudedRegion movie start height (base \ room))
    (hFill : FiniteRegionTiling P (extrudedRegion movie start height (base \ room) \ exterior)) :
    PositiveArrayStage base A B (channels ∪ exterior) start height := by
  let inside := extrudedRegion movie start height room
  let outside := extrudedRegion movie start height (base \ room)
  let both := extrudedRegion movie start height base
  let held := A.below start ∪ B.above start height
  have hPartition : Disjoint inside outside ∧ inside ∪ outside = both := by
    constructor
    · exact extrudedRegion_disjoint movie start height Finset.sdiff_disjoint.symm
    · ext u
      simp only [inside, outside, both, mem_extrudedRegion, Finset.mem_union, Finset.mem_sdiff]
      exact ⟨by tauto, by
        rintro ⟨hl, hu, hb⟩
        by_cases he : movie.removeNth u ∈ room
        · exact Or.inl ⟨hl, hu, he⟩
        · exact Or.inr ⟨hl, hu, hb, he⟩⟩
  have hInside : channels ∪ held ⊆ inside :=
    Finset.union_subset S.reserveSubset
      (Finset.union_subset (ArrayBoundary.below_subset S.inputFits start) (ArrayBoundary.above_subset S.outputFits start))
  have hReserve : channels ∪ exterior ⊆ both := by
    rw [← hPartition.2]
    exact Finset.union_subset (S.reserveSubset.trans Finset.subset_union_left)
      (hExterior.trans Finset.subset_union_right)
  have hHold : held ⊆ inside := Finset.subset_union_right.trans hInside
  refine ⟨(fun p hp => ⟨(S.inputFits p hp).1, (S.inputFits p hp).2.trans hRoom⟩),
    (fun p hp => ⟨(S.outputFits p hp).1, (S.outputFits p hp).2.trans hRoom⟩), hReserve,
    S.boundaryDisjoint, Finset.disjoint_union_left.mpr ⟨S.reserveDisjoint, hPartition.1.symm.mono hExterior hHold⟩, ?_⟩
  have hDiff : both \ ((channels ∪ exterior) ∪ held) =
      (inside \ (channels ∪ held)) ∪ (outside \ exterior) := by
    rw [← hPartition.2]
    ext u
    have hi : u ∈ channels ∪ held → u ∈ inside := fun h => hInside h
    have he : u ∈ exterior → u ∈ outside := fun h => hExterior h
    have hd : u ∈ inside → u ∉ outside := fun h => Finset.disjoint_left.mp hPartition.1 h
    simp only [Finset.mem_sdiff, Finset.mem_union] at hi ⊢
    tauto
  change FiniteRegionTiling P (both \ ((channels ∪ exterior) ∪ held))
  rw [hDiff]
  exact S.positive.union hFill (hPartition.1.mono Finset.sdiff_subset Finset.sdiff_subset)

/-- Use a full-base waiting stage with the entire machine room reserved
and replace that reservation by the positive machine. -/
theorem replace_stationary_room
    (S : PositiveArrayStage room A B channels start height) (hRoom : room ⊆ base)
    (waiting : PositiveArrayStage base (ArrayBoundary.empty P movie scale)
      (ArrayBoundary.empty P movie scale) (exterior ∪ extrudedRegion movie start height room) start height)
    (hAway : Disjoint exterior (extrudedRegion movie start height room)) :
    PositiveArrayStage base A B (channels ∪ exterior) start height := by
  have hEmpty : (ArrayBoundary.empty P movie scale).Fits (base \ room) height := by
    simp [ArrayBoundary.Fits, ArrayBoundary.empty]
  have hW := waiting.restrict_reservedColumns hEmpty hEmpty hAway
  apply S.extend_to_exterior hRoom hW.reserveSubset
  simpa [ArrayBoundary.below, ArrayBoundary.above, ArrayBoundary.empty, arrayInputPrefix, arrayOutputTail]
    using hW.positive

end ContinuousRectangleTilings.ProjectedArray.PositiveArrayStage
