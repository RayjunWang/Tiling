import Theorems.RectangleTilingsProtectedFinalBoundary
import Theorems.RectangleTilingsProtectedArrayRowPorts

/-! Reflect the guarded outer cap to its literal inward-looking array stage. -/

set_option autoImplicit false
set_option maxHeartbeats 2650000
noncomputable section

namespace ContinuousRectangleTilings.ProjectedArray

variable {P : Finset (Box 4)} {M : ℕ+} {movie : Fin 4} {scale : ℕ}

def LiteralMoviePorts.atEqualFace {face target : ℤ} {upper bound : ℕ} {forward : Bool} {U : Finset (Site 4)}
    (S : LiteralMoviePorts M movie face upper bound forward U) (h : face = target) :
    LiteralMoviePorts M movie target upper bound forward U where
  count := S.count
  count_le := S.count_le
  box := S.box
  normal := S.normal
  normal_ne := S.normal_ne
  normal_pos := S.normal_pos
  periodic := S.periodic
  transverse := S.transverse
  on_face := fun p => (S.on_face p).trans h
  disjoint := S.disjoint
  cover := S.cover

/-- An actual outward cap at the top of its own prism can be reflected
to the exact inward array stage, without changing any physical footprint,
array anchor, or projected stream clearance. -/
theorem exists_protectedFinalArrayCapStage {ι : Type*}
    (I : Finset ι) (a : ι → Atom P) (base physical : Finset (Site 3))
    (start : ℤ) (height upper bound : ℕ) (U : Finset (Site 4))
    (S : LiteralMoviePorts M movie (start + (height : ℤ)) upper bound true U)
    (hScale : 0 < scale) (hPhysical : physical ⊆ base)
    (hHeights : ∀ p ∈ I, (a p).height = height)
    (hApart : (I : Set ι).PairwiseDisjoint (fun p => (arrayFootprint movie (a p) scale).finsetCells))
    (hBase : ∀ p ∈ I, (arrayFootprint movie (a p) scale).finsetCells ⊆ base)
    (hDis : Disjoint (arrayInputPrefix I movie scale start a) U)
    (hSub : arrayInputPrefix I movie scale start a ∪ U ⊆ extrudedRegion movie start height (base \ physical))
    (hTile : FiniteRegionTiling P
      (extrudedRegion movie start height (base \ physical) \ (arrayInputPrefix I movie scale start a ∪ U))) :
    let center := start + (start + (height : ℤ))
    let channels := reflectRegion movie center U
    ∃ A : ArrayBoundary P movie scale,
    ∃ T : LiteralMoviePorts M movie start upper bound false channels,
      (∀ p ∈ I, ((a p).tile, (a p).anchor) ∈ A.carriers ∧ A.atom ((a p).tile, (a p).anchor) = a p) ∧
      (∀ p ∈ A.carriers, ∃ q ∈ I, A.atom p = a q) ∧
      A.carriers.card = I.card ∧
      (∃ e : Fin T.count ≃ Fin S.count,
        ∀ p, T.footprint p = S.footprint (e p) ∧ T.normal p = S.normal (e p) ∧
          ∀ j, (T.box p).upper j - (T.box p).lower j = (S.box (e p)).upper j - (S.box (e p)).lower j) ∧
      PositiveArrayStage base A (ArrayBoundary.empty P movie scale)
        (extrudedRegion movie start height physical ∪ channels) start height := by
  classical
  intro center channels
  have hFace : center - (start + (height : ℤ)) = start := by unfold center; omega
  let T := (S.reflect center).atEqualFace hFace
  obtain ⟨A, hCount, hTo, hBelow, _, hFrom⟩ := ArrayBoundary.exists_of_placed I a hScale hApart
  let occupied := arrayInputPrefix I movie scale start a
  let V := I.biUnion fun p => (arrayFootprint movie (a p) scale).finsetCells
  have hRead : occupied = extrudedRegion movie start height V := by
    change arrayInputPrefix I movie scale start a = _
    rw [arrayInputPrefix, extrudedRegion_biUnion]
    apply Finset.biUnion_congr rfl
    intro p hp
    rw [hHeights p hp]
  have hInvar (V : Finset (Site 3)) : reflectRegion movie center (extrudedRegion movie start height V) =
      extrudedRegion movie start height V := by
    rw [reflectRegion_movie_extruded, hFace]
  have hOcc : reflectRegion movie center occupied = occupied := by rw [hRead, hInvar]
  have hPair := reflectRegion_disjoint movie center hDis
  change Disjoint (reflectRegion movie center occupied) channels at hPair
  rw [hOcc] at hPair
  have hPositive := hTile.reflect movie center
  change FiniteRegionTiling P (reflectRegion movie center
    (extrudedRegion movie start height (base \ physical) \ (occupied ∪ U))) at hPositive
  rw [reflectRegion_sdiff, reflectRegion_union, hInvar, hOcc] at hPositive
  have hSub' : occupied ∪ channels ⊆ extrudedRegion movie start height (base \ physical) := by
    rw [← hInvar (base \ physical), ← hOcc, ← reflectRegion_union]
    intro u hu
    exact (mem_reflectRegion _ _ _ _).mpr (hSub ((mem_reflectRegion _ _ _ _).mp hu))
  have hFit : A.Fits base height := by
    intro p hp
    obtain ⟨q, hq, he⟩ := hFrom p hp
    change (A.atom p).height ≤ height ∧ (arrayFootprint movie (A.atom p) scale).finsetCells ⊆ base
    rw [he, hHeights q hq]
    exact ⟨le_rfl, hBase q hq⟩
  have hBoundary : A.below start = occupied := hBelow start
  refine ⟨A, T, hTo, hFrom, hCount, ?_, ?_⟩
  · refine ⟨Equiv.refl _, ?_⟩
    intro p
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
    · rw [hBoundary]
      exact hPair
    · rw [hBoundary]
      exact hSub'
    · rw [hBoundary]
      exact hPositive

end ContinuousRectangleTilings.ProjectedArray
