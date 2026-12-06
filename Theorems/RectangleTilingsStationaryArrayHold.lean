import Theorems.RectangleTilingsBottomPeriodicArrayStage

/-! Hold exact array carriers through a stationary physical slab. -/

set_option autoImplicit false
set_option maxHeartbeats 3200000
noncomputable section

namespace ContinuousRectangleTilings.ProjectedArray

open scoped Classical

variable {P : Finset (Box 4)} {movie : Fin 4} {scale : ℕ}

namespace ArrayBoundary

def footprintSupport (A : ArrayBoundary P movie scale) : Finset (Site 3) :=
  A.carriers.biUnion fun p => (arrayFootprint movie (A.atom p) scale).finsetCells

/-- Literal incoming prefixes and outgoing tails partition the full
unchanged carrier columns when every boundary height fits the slab. -/
theorem below_union_above_eq_full_support (A : ArrayBoundary P movie scale)
    (start : ℤ) (height : ℕ) (hFits : ∀ p ∈ A.carriers, A.height p ≤ height) :
    A.below start ∪ A.above start height = extrudedRegion movie start height A.footprintSupport := by
  have hUnion : A.below start ∪ A.above start height = A.carriers.biUnion (fun p =>
      extrudedRegion movie start (A.height p) (arrayFootprint movie (A.atom p) scale).finsetCells ∪
      extrudedRegion movie (start + (A.height p : ℤ)) (height - A.height p)
        (arrayFootprint movie (A.atom p) scale).finsetCells) := by
    ext u
    simp only [below, above, arrayInputPrefix, arrayOutputTail, Finset.mem_union, Finset.mem_biUnion]
    aesop
  rw [hUnion]
  unfold footprintSupport
  rw [extrudedRegion_biUnion]
  apply Finset.biUnion_congr rfl
  intro p hp
  have h := (extrudedRegion_append movie (arrayFootprint movie (A.atom p) scale).finsetCells
    start (A.height p) (height - A.height p)).2
  simpa only [Nat.add_sub_of_le (hFits p hp)] using h

def periodicRepresentative (A : ArrayBoundary P movie scale) (M : ℕ+) : ArrayBoundary P movie scale :=
  { A with height := fun p => A.height p % (M : ℕ) }

theorem periodicRepresentative_phase (A : ArrayBoundary P movie scale) (M : ℕ+) :
    PhaseMatched (M : ℕ) A (A.periodicRepresentative M) := by
  refine ⟨rfl, ?_⟩
  intro p _
  change Nat.ModEq (M : ℕ) (A.height p) (A.height p % (M : ℕ))
  simp only [Nat.ModEq, Nat.mod_mod]

theorem periodicRepresentative_footprintSupport (A : ArrayBoundary P movie scale) (M : ℕ+) :
    (A.periodicRepresentative M).footprintSupport = A.footprintSupport := rfl

end ArrayBoundary

namespace PositiveArrayStage

/-- A projected positive filler around the full actual array support
gives a stationary stage with the same array boundary on both sides.
Every carrier key, anchor and boundary height is preserved literally. -/
theorem constantInventory_of_projected_tiling (M : ℕ+) (A : ArrayBoundary P movie scale)
    (base physical : Finset (Site 3)) (start : ℤ) (height : ℕ)
    (hM : ∀ R ∈ P, (R movie : ℕ) ∣ (M : ℕ)) (hPeriod : (M : ℕ) ∣ height)
    (hPhysical : physical ⊆ base) (hA : A.Fits (base \ physical) height)
    (hTile : FiniteRegionTiling (deleteAxisPalette P movie) (base \ (physical ∪ A.footprintSupport))) :
    PositiveArrayStage base A A (extrudedRegion movie start height physical) start height := by
  have hFit : A.Fits base height := fun p hp =>
    ⟨(hA p hp).1, (hA p hp).2.trans Finset.sdiff_subset⟩
  have hFull := A.below_union_above_eq_full_support start height (fun p hp => (hA p hp).1)
  refine ⟨hFit, hFit, ?_, ?_, ?_, ?_⟩
  · intro u hu
    obtain ⟨hl, hh, hp⟩ := (mem_extrudedRegion _ _ _ _ _).mp hu
    exact (mem_extrudedRegion _ _ _ _ _).mpr ⟨hl, hh, hPhysical hp⟩
  · apply Finset.disjoint_left.mpr
    intro u hu hv
    obtain ⟨p, hp, hu⟩ := Finset.mem_biUnion.mp hu
    obtain ⟨q, hq, hv⟩ := Finset.mem_biUnion.mp hv
    have hLeft := (mem_extrudedRegion _ _ _ _ _).mp hu
    have hRight := (mem_extrudedRegion _ _ _ _ _).mp hv
    by_cases he : p = q
    · subst q
      exact (not_lt_of_ge hRight.1) hLeft.2.1
    · exact Finset.disjoint_left.mp (A.disjoint hp hq he) hLeft.2.2 hRight.2.2
  · rw [hFull]
    apply Finset.disjoint_left.mpr
    intro u hu hv
    have hp := ((mem_extrudedRegion _ _ _ _ _).mp hu).2.2
    have hf := ((mem_extrudedRegion _ _ _ _ _).mp hv).2.2
    obtain ⟨p, hpc, hFoot⟩ := Finset.mem_biUnion.mp hf
    exact (Finset.mem_sdiff.mp ((hA p hpc).2 hFoot)).2 hp
  · rw [hFull]
    have hPositive := hTile.extruded movie start height (fun R hR => (hM R hR).trans hPeriod)
    have he : extrudedRegion movie start height (base \ (physical ∪ A.footprintSupport)) =
        extrudedRegion movie start height base \
          (extrudedRegion movie start height physical ∪ extrudedRegion movie start height A.footprintSupport) := by
      ext u
      simp only [Finset.mem_sdiff, Finset.mem_union, mem_extrudedRegion]
      tauto
    exact he ▸ hPositive

/-- When the original boundary heights exceed the waiting slab, reduce
only their heights modulo M. Its original carrier set and full support
remain fixed, and the actual boundary is phase-matched to both ends. -/
theorem periodicInventory_hold_of_projected_tiling (M : ℕ+) (A : ArrayBoundary P movie scale)
    (base physical : Finset (Site 3)) (start : ℤ) (height : ℕ)
    (hM : ∀ R ∈ P, (R movie : ℕ) ∣ (M : ℕ)) (hPeriod : (M : ℕ) ∣ height)
    (hHeight : (M : ℕ) ≤ height) (hPhysical : physical ⊆ base)
    (hInside : ∀ p ∈ A.carriers, (arrayFootprint movie (A.atom p) scale).finsetCells ⊆ base \ physical)
    (hTile : FiniteRegionTiling (deleteAxisPalette P movie) (base \ (physical ∪ A.footprintSupport))) :
    (A.periodicRepresentative M).carriers = A.carriers ∧
      ArrayBoundary.PhaseMatched (M : ℕ) A (A.periodicRepresentative M) ∧
      PositiveArrayStage base (A.periodicRepresentative M) (A.periodicRepresentative M)
        (extrudedRegion movie start height physical) start height := by
  refine ⟨rfl, A.periodicRepresentative_phase M, ?_⟩
  apply constantInventory_of_projected_tiling M (A.periodicRepresentative M) base physical start height hM hPeriod hPhysical
  · intro p hp
    exact ⟨(Nat.mod_lt _ M.pos).le.trans hHeight, hInside p hp⟩
  · simpa only [ArrayBoundary.periodicRepresentative_footprintSupport] using hTile

/-- Remove any separately positively tiled lookahead or wrapper shell
from the reserve while leaving the original raw physical union exact.
This never treats a long run as a bounded projected hole. -/
theorem restore_raw_lookahead {base : Finset (Site 3)} {A B : ArrayBoundary P movie scale}
    (raw lookahead : Finset (Site 4)) (start : ℤ) (height : ℕ)
    (h : PositiveArrayStage base A B
      ((raw ∪ lookahead) ∩ extrudedRegion movie start height base) start height)
    (hLookahead : FiniteRegionTiling P
      ((lookahead \ raw) ∩ extrudedRegion movie start height base)) :
    PositiveArrayStage base A B (raw ∩ extrudedRegion movie start height base) start height := by
  have he : (raw ∪ lookahead) ∩ extrudedRegion movie start height base =
      (raw ∩ extrudedRegion movie start height base) ∪
        ((lookahead \ raw) ∩ extrudedRegion movie start height base) := by
    ext u
    simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
    tauto
  rw [he] at h
  apply h.restoreReserve _ hLookahead
  apply Finset.disjoint_left.mpr
  intro u hu hv
  exact (Finset.mem_sdiff.mp (Finset.mem_inter.mp hv).1).2 (Finset.mem_inter.mp hu).1

end PositiveArrayStage

end ContinuousRectangleTilings.ProjectedArray
