import Theorems.RectangleTilingsPositiveSelectedMixedSpine
import Theorems.RectangleTilingsNativeSlotFromPlanarFamily
import Theorems.RectangleTilingsActualPhaseStationaryGeometry
import Theorems.RectangleTilingsWallGridRegularCuts

/-! Embed the same positive normal-first spine into every actual target
block.  Its original slice paths, literal fine cuts and positive wrapper
are transported without changing any physical box or projected owner.
-/

set_option autoImplicit false
set_option maxHeartbeats 9500000
noncomputable section

namespace ContinuousRectangleTilings
open scoped Classical

theorem PositivePhaseSpine.nativeFirst_projected_nativeGeometry
    {Q : Finset (Box 3)} (movie : Fin 4) (axis : Fin 3) (A : HalfOpenLatticeBox 3)
    (lo hi time : ℤ) (M : ℕ+) (height C fine : ℕ)
    (hHeight : 0 < height) (hC : 0 < C) (hFit : C ≤ height)
    (hFine : 0 < fine) (hDiv : C ∣ fine)
    (hSpan : ∀ j ≠ axis, (C : ℤ) ≤ A.upper j - A.lower j) :
    let eMovie := phaseMovieFirstEquiv movie axis
    let f := phaseLateralEquiv movie axis eMovie (phaseMovieFirstEquiv_spec movie axis)
    let e := phaseNativeFirstEquiv axis f
    let normalized := A.reindex e
    ∀ {ν : Type} [Fintype ν] (F : ν → HalfOpenLatticeBox 3) (physical outside : Finset (Site 3)),
    PositivePhaseSpine Q normalized lo hi M fine normalized.lower physical outside F →
    ∀ z, lo ≤ z → z < hi → z ≡ lo [ZMOD (M : ℤ)] →
    let native := fun p => (F p).reindex e.symm
    let active := Finset.univ.filter fun p => (native p).lower axis ≤ z ∧ z + (M : ℤ) ≤ (native p).upper axis
    let base := (projectedLatticeBox (extrudedBox movie time height A) (movie.succAbove axis)).reindex eMovie
    let box := fun p => (projectedLatticeBox (extrudedBox movie time height (native p)) (movie.succAbove axis)).reindex eMovie
    (∀ p ∈ active, HasRegularEndpoints base C (box p)) ∧
      RegionPathConnected LatticeUnitAdjacent (base.cells \ ((active.biUnion fun p => (box p).finsetCells) : Set (Site 3))) ∧
      (base.finsetCells \ active.biUnion (fun p => (box p).finsetCells)).Nonempty := by
  intro eMovie f e normalized ν inst F physical outside S z hLo hHi hZ native active base box
  have hGrid (p : ν) (j : Fin 3) (hj : j ≠ axis) :
      ∃ l ≤ regularBoxWidth A j / C, ∃ r ≤ regularBoxWidth A j / C,
        (native p).lower j = regularIntervalCut (A.lower j) (regularBoxWidth A j) C l ∧
        (native p).upper j = regularIntervalCut (A.lower j) (regularBoxWidth A j) C r := by
    let k := e.symm j
    have hk : k ≠ 0 := by
      intro hk
      apply hj
      have he := congrArg e hk
      simpa only [k, e.apply_symm_apply, e, phaseNativeFirstEquiv_zero] using he
    have hSp : (C : ℤ) ≤ normalized.upper k - normalized.lower k := by
      simpa only [normalized, HalfOpenLatticeBox.reindex, reindexSite_apply, k, e.apply_symm_apply] using hSpan j hj
    obtain ⟨l, hl, hL⟩ := RegularCutAt.of_wallTrimmedGridCuts normalized k ((F p).lower k) hC hFine hDiv hSp
      (S.fineCuts p k hk).1
    obtain ⟨r, hr, hR⟩ := RegularCutAt.of_wallTrimmedGridCuts normalized k ((F p).upper k) hC hFine hDiv hSp
      (S.fineCuts p k hk).2
    refine ⟨l, ?_, r, ?_, ?_, ?_⟩
    · simpa only [regularBoxWidth, normalized, HalfOpenLatticeBox.reindex, reindexSite_apply, k, e.apply_symm_apply] using hl
    · simpa only [regularBoxWidth, normalized, HalfOpenLatticeBox.reindex, reindexSite_apply, k, e.apply_symm_apply] using hr
    · simpa only [regularBoxWidth, normalized, native, HalfOpenLatticeBox.reindex, reindexSite_apply, k, e.apply_symm_apply] using hL
    · simpa only [regularBoxWidth, normalized, native, HalfOpenLatticeBox.reindex, reindexSite_apply, k, e.apply_symm_apply] using hR
  have hPaths := nativeFirst_phaseSlice_to_moviePrisms A axis f Finset.univ F M z time height hHeight
    (fun p _ => (S.normal p).2.2.trans hZ.symm) (S.slice z hLo hHi).1 (S.slice z hLo hHi).2
  refine ⟨fun p _ => (HasRegularEndpoints.projected_stationary_phase hC movie axis time height hFit
    (hGrid p)).reindex_phase eMovie, ?_, ?_⟩
  all_goals
    have hBase : base = tailPrismBox time height (phaseLateralBox A axis f) :=
      projected_stationary_phase_movieFirst movie axis eMovie (phaseMovieFirstEquiv_spec movie axis) time height A
    have hBoxes : box = fun p => tailPrismBox time height (phaseLateralBox (native p) axis f) := by
      funext p
      exact projected_stationary_phase_movieFirst movie axis eMovie (phaseMovieFirstEquiv_spec movie axis) time height (native p)
    rw [hBase, hBoxes]
  · exact hPaths.1
  · exact hPaths.2

theorem PositivePhaseSpine.nativeFirst_positive_readback
    {Q : Finset (Box 3)} (axis : Fin 3) (f : Fin 2 ≃ Fin 2) (A : HalfOpenLatticeBox 3)
    (lo hi : ℤ) (M fine : ℕ) (physical outside : Finset (Site 3)) :
    let e := phaseNativeFirstEquiv axis f
    let normalized := A.reindex e
    ∀ {ν : Type} [Fintype ν] (F : ν → HalfOpenLatticeBox 3),
    PositivePhaseSpine (reindexPalette e Q) normalized lo hi M fine normalized.lower
      (reindexRegion e physical) (reindexRegion e outside) F →
    FiniteRegionTiling Q
      (((phaseCapCells A axis lo hi ∪ Finset.univ.biUnion (fun p => ((F p).reindex e.symm).finsetCells)) \ physical) \ outside) := by
  intro e normalized ν inst F S
  have h := S.positive.reindex e.symm
  rw [reindexPalette_symm_reindex] at h
  have hInverse : normalized.reindex e.symm = A := by
    apply HalfOpenLatticeBox.ext <;> funext j
    all_goals simp only [normalized, HalfOpenLatticeBox.reindex, reindexSite_apply, Equiv.apply_symm_apply]
  have hCaps : reindexRegion e.symm (phaseCapCells normalized 0 lo hi) = phaseCapCells A axis lo hi := by
    rw [phaseCaps_reindex, hInverse]
    change phaseCapCells A (e 0) lo hi = _
    rw [phaseNativeFirstEquiv_zero]
  rw [reindexRegion_sdiff, reindexRegion_sdiff, reindexRegion_union, hCaps,
    reindexRegion_symm_reindex, reindexRegion_symm_reindex, reindexRegion_biUnion] at h
  simp_rw [← HalfOpenLatticeBox.reindex_finsetCells] at h
  exact h

end ContinuousRectangleTilings
