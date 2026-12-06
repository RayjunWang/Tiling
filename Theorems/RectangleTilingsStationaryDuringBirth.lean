import Theorems.RectangleTilingsSpatialArrayStages
import Theorems.RectangleTilingsStationaryArrayHold

/-! Keep existing array carriers through a literal event stage. -/

set_option autoImplicit false
set_option maxHeartbeats 3300000

noncomputable section

namespace ContinuousRectangleTilings.ProjectedArray.PositiveArrayStage

variable {P : Finset (Box 4)} {movie : Fin 4} {scale : ℕ}

theorem restrict_reservedColumns
    {base columns : Finset (Site 3)} {A B : ArrayBoundary P movie scale}
    {keep : Finset (Site 4)} {start : ℤ} {height : ℕ}
    (stage : PositiveArrayStage base A B (keep ∪ extrudedRegion movie start height columns) start height)
    (hA : A.Fits (base \ columns) height) (hB : B.Fits (base \ columns) height)
    (hKeep : Disjoint keep (extrudedRegion movie start height columns)) :
    PositiveArrayStage (base \ columns) A B keep start height := by
  have hRestrict := extrudedRegion_sdiff_set movie start height base columns
  refine ⟨hA, hB, ?_, stage.boundaryDisjoint, stage.reserveDisjoint.mono_left Finset.subset_union_left, ?_⟩
  · rw [hRestrict]
    intro u hu
    exact Finset.mem_sdiff.mpr
      ⟨stage.reserveSubset (Finset.mem_union_left _ hu), Finset.disjoint_left.mp hKeep hu⟩
  · rw [hRestrict]
    have he :
        (extrudedRegion movie start height base \ extrudedRegion movie start height columns) \
          (keep ∪ (A.below start ∪ B.above start height)) =
        extrudedRegion movie start height base \
          ((keep ∪ extrudedRegion movie start height columns) ∪ (A.below start ∪ B.above start height)) := by
      ext u
      simp only [Finset.mem_sdiff, Finset.mem_union]
      tauto
    rw [he]
    exact stage.positive

/-- A birth stage can share its movie interval with the exact stored
array inventory in separate literal columns. Only the stored heights
are replaced by representatives modulo M. -/
theorem keepStationaryArraysDuringBirth
    (M : ℕ+) (hM : ∀ R ∈ P, (R movie : ℕ) ∣ (M : ℕ))
    (stored born : ArrayBoundary P movie scale) (base : Finset (Site 3))
    (start : ℤ) (height : ℕ) (keep : Finset (Site 4)) (hScale : 0 < scale)
    (hPeriod : (M : ℕ) ∣ height) (hHeight : (M : ℕ) ≤ height)
    (hInside : stored.footprintSupport ⊆ base)
    (hBorn : born.Fits (base \ stored.footprintSupport) height)
    (hKeep : Disjoint keep (extrudedRegion movie start height stored.footprintSupport))
    (stage : PositiveArrayStage base (ArrayBoundary.empty P movie scale) born
      (keep ∪ extrudedRegion movie start height stored.footprintSupport) start height) :
    ∃ L R : ArrayBoundary P movie scale,
      L.PhaseMatched (M : ℕ) stored ∧
      R.carriers = stored.carriers ∪ born.carriers ∧
      (∀ p ∈ stored.carriers, Nat.ModEq (M : ℕ) (R.height p) (stored.height p)) ∧
      (∀ p ∈ born.carriers, R.height p = born.height p) ∧
      PositiveArrayStage base L R keep start height := by
  classical
  let W := stored.footprintSupport
  let S := stored.periodicRepresentative M
  have hPhase : stored.PhaseMatched (M : ℕ) S := stored.periodicRepresentative_phase M
  have hSup : S.footprintSupport = W := stored.periodicRepresentative_footprintSupport M
  have hFit (p : ArrayCarrier P) (hp : p ∈ S.carriers) : (S.height p) ≤ height := by
    change stored.height p % (M : ℕ) ≤ height
    exact (Nat.mod_lt _ M.pos).le.trans hHeight
  have hFitS : S.Fits (W \ ∅) height := by
    intro p hp
    refine ⟨hFit p hp, ?_⟩
    rw [Finset.sdiff_empty, ← hSup]
    exact Finset.subset_biUnion_of_mem (fun c => (arrayFootprint movie (S.atom c) scale).finsetCells) hp
  have hRegion : W \ ((∅ : Finset (Site 3)) ∪ S.footprintSupport) = ∅ := by simp [hSup]
  have hWait := constantInventory_of_projected_tiling M S W ∅ start height hM hPeriod
    (Finset.empty_subset _) hFitS (hRegion.symm ▸ FiniteRegionTiling.empty (deleteAxisPalette P movie))
  have hWait0 : PositiveArrayStage W S S ∅ start height := by
    have hz : extrudedRegion movie start height (∅ : Finset (Site 3)) = ∅ := by simp [extrudedRegion]
    rwa [hz] at hWait
  have hEmpty : (ArrayBoundary.empty P movie scale).Fits (base \ W) height := by
    intro p hp
    exact (Finset.notMem_empty p hp).elim
  have active := restrict_reservedColumns stage hEmpty hBorn hKeep
  have hApart : Disjoint (base \ W) W := Finset.sdiff_disjoint
  let L := (ArrayBoundary.empty P movie scale).spatialUnion S active.inputFits hWait0.inputFits hApart
  let R := born.spatialUnion S active.outputFits hWait0.outputFits hApart
  have hOut : Disjoint born.carriers S.carriers :=
    ArrayBoundary.disjointCarriers active.outputFits hWait0.outputFits hApart hScale
  have hReadBase : (base \ W) ∪ W = base := Finset.sdiff_union_of_subset hInside
  have hMerged := active.spatialUnion hWait0 hApart hScale
  refine ⟨L, R, ?_, ?_, ?_, ?_, ?_⟩
  · constructor
    · change (∅ : Finset (ArrayCarrier P)) ∪ S.carriers = stored.carriers
      rw [Finset.empty_union, ← hPhase.1]
    · intro p hp
      have hp' : p ∈ stored.carriers := by simpa only [L, ArrayBoundary.spatialUnion, ArrayBoundary.empty,
        Finset.empty_union, ← hPhase.1] using hp
      change Nat.ModEq (M : ℕ)
        (if p ∈ (ArrayBoundary.empty P movie scale).carriers then (ArrayBoundary.empty P movie scale).height p
          else S.height p) (stored.height p)
      simp only [ArrayBoundary.empty, Finset.notMem_empty, if_false]
      exact (hPhase.2 p hp').symm
  · change born.carriers ∪ S.carriers = stored.carriers ∪ born.carriers
    rw [← hPhase.1, Finset.union_comm]
  · intro p hp
    have hp' : p ∈ S.carriers := hPhase.1 ▸ hp
    have hn := fun hb => Finset.disjoint_left.mp hOut hb hp'
    change Nat.ModEq (M : ℕ) (if p ∈ born.carriers then born.height p else S.height p) _
    rw [if_neg hn]
    exact (hPhase.2 p hp).symm
  · intro p hp
    change (if p ∈ born.carriers then born.height p else S.height p) = born.height p
    exact if_pos hp
  · change PositiveArrayStage ((base \ W) ∪ W) L R (keep ∪ ∅) start height at hMerged
    rwa [hReadBase, Finset.union_empty] at hMerged

end ContinuousRectangleTilings.ProjectedArray.PositiveArrayStage

