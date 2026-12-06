import Theorems.RectangleTilingsPhysicalArrayUpdates
import Theorems.RectangleTilingsStationaryArrayHold
import Theorems.RectangleTilingsRestoreForeignPadding

/-! Reserve the unchanged track footprints through a genuine movie
processor and restore each original array update inside its own column. -/

set_option autoImplicit false
set_option maxHeartbeats 1300000

namespace ContinuousRectangleTilings.ProjectedArray.ArrayBoundary

variable {P : Finset (Box 4)} {movie : Fin 4} {scale : ℕ}

theorem upwardWithMovieExterior_positive
    (A : ArrayBoundary P movie scale) (inc : ArrayCarrier P → ℕ) (M height : ℕ) (start : ℤ)
    (base : Finset (Site 3)) (reserve : Finset (Site 4))
    (hM : ∀ R ∈ P, (R movie : ℕ) ∣ M) (hH : M ∣ height)
    (hFit : ∀ p ∈ A.carriers, A.height p + inc p ≤ height)
    (hInc : ∀ p ∈ A.carriers, (p.1.val movie : ℕ) ∣ inc p)
    (hBase : A.footprintSupport ⊆ base)
    (hReserve : reserve ⊆ extrudedRegion movie start height base)
    (hApart : Disjoint reserve (extrudedRegion movie start height A.footprintSupport))
    (hFill : FiniteRegionTiling P (extrudedRegion movie start height base \
      (reserve ∪ extrudedRegion movie start height A.footprintSupport))) :
    PositiveArrayStage base A (A.upwardBy inc) reserve start height := by
  let B := A.upwardBy inc
  let foot (p : ArrayCarrier P) := (arrayFootprint movie (A.atom p) scale).finsetCells
  let columns := extrudedRegion movie start height A.footprintSupport
  have hSupport (p : ArrayCarrier P) (hp : p ∈ A.carriers) : foot p ⊆ A.footprintSupport :=
    Finset.subset_biUnion_of_mem foot hp
  have hAF : A.Fits A.footprintSupport height := fun p hp => ⟨by have h := hFit p hp; omega, hSupport p hp⟩
  have hBF : B.Fits A.footprintSupport height := fun p hp => ⟨hFit p hp, hSupport p hp⟩
  have hIn := A.below_subset hAF start
  have hOut := B.above_subset hBF start
  have hPair : A.below start ∪ B.above start height ⊆ columns := Finset.union_subset hIn hOut
  have hAx : columns ⊆ extrudedRegion movie start height base := by
    intro u hu
    obtain ⟨hl, hh, hp⟩ := (mem_extrudedRegion _ _ _ _ _).mp hu
    exact (mem_extrudedRegion _ _ _ _ _).mpr ⟨hl, hh, hBase hp⟩
  have hEmpty : FiniteRegionTiling (deleteAxisPalette P movie)
      (A.footprintSupport \ A.carriers.biUnion foot) := by
    change FiniteRegionTiling (deleteAxisPalette P movie)
      ((A.carriers.biUnion foot) \ A.carriers.biUnion foot)
    rw [Finset.sdiff_self]
    exact FiniteRegionTiling.empty _
  have hStep := arrayHeightStage_positive A.carriers movie M scale height start A.footprintSupport
    A.atom inc hM hH hFit hInc hSupport A.disjoint hEmpty
  change FiniteRegionTiling P (columns \ (A.below start ∪ B.above start height)) at hStep
  have hStage := FiniteRegionTiling.restore_foreign_padding hPair (Finset.union_subset hReserve hAx)
    hApart.symm hStep hFill
  refine ⟨?_, ?_, hReserve, ?_, hApart.mono_right hPair, hStage⟩
  · exact fun p hp => ⟨(hAF p hp).1, (hSupport p hp).trans hBase⟩
  · exact fun p hp => ⟨hFit p hp, (hSupport p hp).trans hBase⟩
  · apply Finset.disjoint_left.mpr
    intro u hu hv
    obtain ⟨p, hp, hu⟩ := Finset.mem_biUnion.mp hu
    obtain ⟨q, hq, hv⟩ := Finset.mem_biUnion.mp hv
    obtain ⟨_, hUp, hpu⟩ := (mem_extrudedRegion _ _ _ _ _).mp hu
    obtain ⟨hLow, _, hqv⟩ := (mem_extrudedRegion _ _ _ _ _).mp hv
    by_cases he : p = q
    · subst q
      change u movie < start + (A.height p : ℤ) at hUp
      change start + ((A.height p + inc p : ℕ) : ℤ) ≤ u movie at hLow
      omega
    · exact Finset.disjoint_left.mp (A.disjoint hp hq he) hpu hqv

end ContinuousRectangleTilings.ProjectedArray.ArrayBoundary
