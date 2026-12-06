import Theorems.RectangleTilingsProtectedFinalArrayCapStage
import Theorems.RectangleTilingsStationaryArrayHold

/-! Reflect a collared cap without reselecting any array carrier or height. -/

set_option autoImplicit false
set_option maxHeartbeats 4700000
noncomputable section

namespace ContinuousRectangleTilings.ProjectedArray.ArrayBoundary

open scoped Classical

theorem reflect_preparedCollaredCap {P : Finset (Box 4)} {M : ℕ+} {movie : Fin 4} {scale : ℕ}
    (A : ArrayBoundary P movie scale) (base physical : Finset (Site 3))
    (start : ℤ) (height upper bound : ℕ) (U : Finset (Site 4))
    (S : LiteralMoviePorts M movie (start + (height : ℤ)) upper bound true U)
    (hHeight : ∀ p ∈ A.carriers, A.height p = height)
    (hArray : A.footprintSupport ⊆ base) (hPhysical : physical ⊆ base)
    (hApart : Disjoint A.footprintSupport physical) :
    let patched := extrudedRegion movie start height (base \ (physical ∪ A.footprintSupport))
    let center := start + (start + (height : ℤ))
    let channels := reflectRegion movie center U
    U ⊆ patched → FiniteRegionTiling P (patched \ U) →
    ∃ T : LiteralMoviePorts M movie start upper bound false channels,
    ∃ e : Fin T.count ≃ Fin S.count,
      (∀ p, T.footprint p = S.footprint (e p) ∧ T.normal p = S.normal (e p) ∧
        ∀ j, (T.box p).upper j - (T.box p).lower j = (S.box (e p)).upper j - (S.box (e p)).lower j) ∧
      PositiveArrayStage base A (ArrayBoundary.empty P movie scale)
        (extrudedRegion movie start height physical ∪ channels) start height := by
  intro patched center channels hSub hTile
  have hFace : center - (start + (height : ℤ)) = start := by dsimp only [center]; omega
  let T := (S.reflect center).atEqualFace hFace
  have hRead : A.below start = extrudedRegion movie start height A.footprintSupport := by
    rw [ArrayBoundary.footprintSupport, extrudedRegion_biUnion]
    unfold below arrayInputPrefix
    exact Finset.biUnion_congr rfl fun p hp => by
      change extrudedRegion movie start (A.height p) (arrayFootprint movie (A.atom p) scale).finsetCells = _
      rw [hHeight p hp]
  have hFit : A.Fits base height := fun p hp =>
    ⟨(hHeight p hp).le, (Finset.subset_biUnion_of_mem _ hp).trans hArray⟩
  have hReflect : reflectRegion movie center patched = patched := by
    change reflectRegion movie center (extrudedRegion movie start height _) = _
    rw [reflectRegion_movie_extruded, hFace]
  have hChannels : channels ⊆ patched := by
    intro u hu
    rw [← hReflect]
    exact (mem_reflectRegion _ _ _ _).mpr (hSub ((mem_reflectRegion _ _ _ _).mp hu))
  have hNewTile : FiniteRegionTiling P (patched \ channels) := by
    have h := hTile.reflect movie center
    rwa [reflectRegion_sdiff, hReflect] at h
  refine ⟨T, Equiv.refl _, ?_, ?_⟩
  · intro p
    refine ⟨S.reflect_footprint center p, rfl, ?_⟩
    intro j
    change ((S.box p).reflect movie center).upper j - ((S.box p).reflect movie center).lower j =
      (S.box p).upper j - (S.box p).lower j
    by_cases he : j = movie
    · subst j
      simp only [HalfOpenLatticeBox.reflect, Function.update_self]
      ring
    · simp only [HalfOpenLatticeBox.reflect, Function.update_of_ne he]
  · apply PositiveArrayStage.final_of_compiledBoundary A base physical start height channels hFit hPhysical
    · rw [hRead]
      apply Finset.disjoint_left.mpr
      intro u hu hv
      exact (Finset.mem_sdiff.mp ((mem_extrudedRegion _ _ _ _ _).mp (hChannels hv)).2.2).2
        (Finset.mem_union_right _ ((mem_extrudedRegion _ _ _ _ _).mp hu).2.2)
    · rw [hRead]
      apply Finset.union_subset
      · intro u hu
        obtain ⟨hl, hi, hArray⟩ := (mem_extrudedRegion _ _ _ _ _).mp hu
        exact (mem_extrudedRegion _ _ _ _ _).mpr
          ⟨hl, hi, Finset.mem_sdiff.mpr ⟨‹A.footprintSupport ⊆ base› hArray, fun hP =>
            Finset.disjoint_left.mp hApart hArray hP⟩⟩
      · exact hChannels.trans (by
          intro u hu
          obtain ⟨hl, hi, hBase⟩ := (mem_extrudedRegion _ _ _ _ _).mp hu
          exact (mem_extrudedRegion _ _ _ _ _).mpr ⟨hl, hi, Finset.mem_sdiff.mpr
            ⟨(Finset.mem_sdiff.mp hBase).1, fun hP => (Finset.mem_sdiff.mp hBase).2 (Finset.mem_union_left _ hP)⟩⟩)
    · rw [hRead]
      have hCut : extrudedRegion movie start height (base \ physical) \
          (extrudedRegion movie start height A.footprintSupport ∪ channels) = patched \ channels := by
        ext u
        simp only [patched, Finset.mem_sdiff, Finset.mem_union, mem_extrudedRegion]
        tauto
      exact hCut.symm ▸ hNewTile

end ContinuousRectangleTilings.ProjectedArray.ArrayBoundary
