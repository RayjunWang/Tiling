import Theorems.RectangleTilingsLiteralMovieAssembly
import Theorems.RectangleTilingsReflectedOuterCap

/-! Literal initial and final array states of the two outer caps. -/

set_option autoImplicit false
set_option maxHeartbeats 2200000
noncomputable section

namespace ContinuousRectangleTilings

open scoped Classical

namespace ProjectedArray

variable {P : Finset (Box 4)} {movie : Fin 4} {scale : ℕ} {base : Finset (Site 3)}

/-- Reflecting a full-height final cap gives an initial cap whose
outgoing arrays start at height zero on the same literal footprints.
The physical reserve and every port are reflected, not discarded. -/
theorem PositiveArrayStage.reverseFullFinal
    {A : ArrayBoundary P movie scale} {reserve : Finset (Site 4)} {start : ℤ} {height : ℕ}
    (h : PositiveArrayStage base A (ArrayBoundary.empty P movie scale) reserve start height)
    (hFull : ∀ p ∈ A.carriers, A.height p = height) :
    ∃ B : ArrayBoundary P movie scale,
      B.carriers = A.carriers ∧ (∀ p ∈ B.carriers, B.height p = 0) ∧
      B.above start height = A.below start ∧
      PositiveArrayStage base (ArrayBoundary.empty P movie scale) B
        (reflectRegion movie (start + start + (height : ℤ)) reserve) start height := by
  let B : ArrayBoundary P movie scale := ⟨A.carriers, fun _ => 0, A.disjoint⟩
  let center := start + start + (height : ℤ)
  have hFix (U : Finset (Site 3)) : reflectRegion movie center (extrudedRegion movie start height U) =
      extrudedRegion movie start height U := by
    rw [reflectRegion_movie_extruded]
    have he : center - (start + (height : ℤ)) = start := by dsimp only [center]; omega
    rw [he]
  have hOut : B.above start height = A.below start := by
    unfold ArrayBoundary.above ArrayBoundary.below arrayInputPrefix arrayOutputTail
    apply Finset.biUnion_congr rfl
    intro p hp
    change extrudedRegion movie (start + ((0 : ℕ) : ℤ)) (height - 0)
      (arrayFootprint movie (B.atom p) scale).finsetCells =
      extrudedRegion movie start (A.height p) (arrayFootprint movie (A.atom p) scale).finsetCells
    rw [hFull p hp]
    simp only [Nat.cast_zero, add_zero, Nat.sub_zero]
    rfl
  have hFixInput : reflectRegion movie center (A.below start) = A.below start := by
    unfold ArrayBoundary.below arrayInputPrefix
    rw [reflectRegion_biUnion]
    apply Finset.biUnion_congr rfl
    intro p hp
    rw [show (A.atom p).height = height from hFull p hp]
    exact hFix _
  have hEmptyIn : (ArrayBoundary.empty P movie scale).below start = ∅ := by
    simp [ArrayBoundary.empty, ArrayBoundary.below, arrayInputPrefix]
  have hEmptyOut : (ArrayBoundary.empty P movie scale).above start height = ∅ := by
    simp [ArrayBoundary.empty, ArrayBoundary.above, arrayOutputTail]
  have hDis : Disjoint reserve (A.below start) := by
    simpa only [hEmptyOut, Finset.union_empty] using h.reserveDisjoint
  have hTile : FiniteRegionTiling P (extrudedRegion movie start height base \ (reserve ∪ A.below start)) := by
    simpa only [hEmptyOut, Finset.union_empty] using h.positive
  have hReflectTile := hTile.reflect movie center
  rw [reflectRegion_sdiff, reflectRegion_union, hFix, hFixInput] at hReflectTile
  refine ⟨B, rfl, fun _ _ => rfl, hOut, ?_⟩
  refine ⟨by simp [ArrayBoundary.Fits, ArrayBoundary.empty], ?_, ?_, ?_, ?_, ?_⟩
  · intro p hp
    refine ⟨Nat.zero_le _, ?_⟩
    change (arrayFootprint movie (A.atom p) scale).finsetCells ⊆ base
    exact (h.inputFits p hp).2
  · rw [← hFix base]
    intro u hu
    exact (mem_reflectRegion _ _ _ _).mpr (h.reserveSubset ((mem_reflectRegion _ _ _ _).mp hu))
  · rw [hEmptyIn]
    simp
  · rw [hEmptyIn, Finset.empty_union, hOut]
    simpa only [hFixInput] using reflectRegion_disjoint movie center hDis
  · rw [hEmptyIn, Finset.empty_union, hOut]
    exact hReflectTile

/-- Apply the same checked cap compiler at the bottom. Reflection puts
all literal ports on the inner side and retains the exact arrays. -/
theorem initialStage_of_reflectedCompiledCap {ι : Type*}
    (I : Finset ι) (a : ι → Atom P) (start : ℤ) (height : ℕ)
    (base physical : Finset (Site 3)) (ports : Finset (Site 4))
    (hScale : 0 < scale) (hHeight : 0 < height) (hPhysical : physical ⊆ base)
    (hType : ∀ p ∈ I, (a p).height = height)
    (hPair : (I : Set ι).PairwiseDisjoint (fun p => (arrayFootprint movie (a p) scale).finsetCells))
    (hDisjoint : Disjoint (arrayInputPrefix I movie scale start a) ports)
    (hSub : arrayInputPrefix I movie scale start a ∪ ports ⊆ extrudedRegion movie start height (base \ physical))
    (hFill : FiniteRegionTiling P (extrudedRegion movie start height (base \ physical) \
      (arrayInputPrefix I movie scale start a ∪ ports))) :
    ∃ B : ArrayBoundary P movie scale,
      B.carriers.card = I.card ∧ (∀ p ∈ B.carriers, B.height p = 0) ∧
      B.above start height = arrayInputPrefix I movie scale start a ∧
      PositiveArrayStage base (ArrayBoundary.empty P movie scale) B
        (extrudedRegion movie start height physical ∪
          reflectRegion movie (start + start + (height : ℤ)) ports) start height := by
  obtain ⟨A, hCard, hFull, hRead, hStage⟩ := finalStage_of_compiledCap I a start height base physical ports
    hScale hHeight hPhysical hType hPair hDisjoint hSub hFill
  obtain ⟨B, hCarriers, hZero, hOut, hInitial⟩ := hStage.reverseFullFinal hFull
  have hFix : reflectRegion movie (start + start + (height : ℤ)) (extrudedRegion movie start height physical) =
      extrudedRegion movie start height physical := by
    rw [reflectRegion_movie_extruded]
    have he : start + start + (height : ℤ) - (start + (height : ℤ)) = start := by omega
    rw [he]
  rw [reflectRegion_union, hFix] at hInitial
  exact ⟨B, by rw [hCarriers]; exact hCard, hZero, hOut.trans hRead, hInitial⟩

end ProjectedArray

theorem reflectedCapPort_inner_face (Q : HalfOpenLatticeBox 4) (movie : Fin 4)
    (start : ℤ) (height : ℕ) (hFace : Q.lower movie = start) :
    (Q.reflect movie (start + start + (height : ℤ))).upper movie = start + (height : ℤ) := by
  simp only [HalfOpenLatticeBox.reflect, Function.update_self, hFace]
  omega

end ContinuousRectangleTilings
