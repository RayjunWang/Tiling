import Theorems.RectangleTilingsOrientedRecodingCharge
import Theorems.RectangleTilingsStationaryArrayHold
import Theorems.RectangleTilingsRefineStageReserves

/-! The exact remaining positive phase-filler region, with its true
charge derived and unchanged array columns retained literally. -/

set_option autoImplicit false
set_option maxHeartbeats 2400000
noncomputable section

namespace ContinuousRectangleTilings.ProjectedArray.LiteralMoviePorts.RecodingLayout

open scoped Classical

variable {M : ℕ+} {movie : Fin 4} {face : ℤ} {upper countBound : ℕ} {forward : Bool}
    {U : Finset (Site 4)} {T : LiteralMoviePorts M movie face upper countBound forward U}
    {W : EventInterval} {base : HalfOpenLatticeBox 3} {κ : Type}
    {J : Finset κ} {obstacle : κ → HalfOpenLatticeBox 3} {minimum central gap margin : ℕ}

def literalResidual (L : RecodingLayout T W base J obstacle minimum central gap margin)
    (foreign : Finset (Site 3)) : Finset (Site 4) :=
  extrudedRegion movie W.lower W.width (base.finsetCells \ foreign) \ (L.inputRegion ∪ L.outputRegion)

theorem literalResidual_charge_zero {P : Finset (Box 4)} (hP : TwoAxisCondition P)
    (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ))
    (L : RecodingLayout T W base J obstacle minimum central gap margin) (hPeriod : (M : ℕ) ∣ W.width)
    (foreign : Finset (Site 3))
    (hForeign : finiteRegionCharge (deleteAxisPalette P movie) (base.finsetCells \ foreign) = 0)
    (hDisjoint : Disjoint (L.inputRegion ∪ L.outputRegion)
      (extrudedRegion movie W.lower W.width foreign)) :
    finiteRegionCharge P (L.literalResidual foreign) = 0 := by
  have hSub : L.inputRegion ∪ L.outputRegion ⊆ extrudedRegion movie W.lower W.width (base.finsetCells \ foreign) := by
    intro x hx
    obtain ⟨hl, hu, hb⟩ := (mem_extrudedRegion _ _ _ _ _).mp (L.regions_subset_slab hx)
    exact (mem_extrudedRegion _ _ _ _ _).mpr ⟨hl, hu, Finset.mem_sdiff.mpr ⟨hb, fun hf =>
      Finset.disjoint_left.mp hDisjoint hx ((mem_extrudedRegion _ _ _ _ _).mpr ⟨hl, hu, hf⟩)⟩⟩
  have hBase := finiteRegionCharge_extruded_zero_of_projected_zero P movie W.lower W.width
    (fun R hR => (hM R hR movie).trans hPeriod) (base.finsetCells \ foreign) hForeign
  have hClips := (L.clips_disjoint_and_charge_zero hP hM hPeriod).2
  rw [literalResidual, finiteRegionCharge_sdiff_of_subset _ _ _ hSub, hBase, hClips, sub_zero]

theorem projected_residual_with_arrays_zero {P : Finset (Box 4)} {scale : ℕ}
    (A : ArrayBoundary P movie scale) (physical : Finset (Site 3))
    (hA : A.Fits (base.finsetCells \ physical) W.width)
    (hPhysical : finiteRegionCharge (deleteAxisPalette P movie) (base.finsetCells \ physical) = 0) :
    finiteRegionCharge (deleteAxisPalette P movie) (base.finsetCells \ (physical ∪ A.footprintSupport)) = 0 := by
  have hSub : A.footprintSupport ⊆ base.finsetCells \ physical := by
    intro x hx
    obtain ⟨p, hp, hx⟩ := Finset.mem_biUnion.mp hx
    exact (hA p hp).2 hx
  have hZero : finiteRegionCharge (deleteAxisPalette P movie) A.footprintSupport = 0 :=
    (FiniteRegionTiling.biUnion A.carriers _ A.disjoint
      (fun p _ => arrayFootprint_positive movie (A.atom p) scale)).charge_eq_zero
  have hRead : base.finsetCells \ (physical ∪ A.footprintSupport) =
      (base.finsetCells \ physical) \ A.footprintSupport := by
    ext x
    simp only [Finset.mem_sdiff, Finset.mem_union]
    tauto
  rw [hRead, finiteRegionCharge_sdiff_of_subset _ _ _ hSub, hPhysical, hZero, sub_zero]

/-- The only positive filler input is precisely the actual literal
residual. Both external boundaries use the same original carrier keys,
anchors and individual heights. -/
theorem constantArrayStage_of_literalResidual {P : Finset (Box 4)} {scale : ℕ}
    (L : RecodingLayout T W base J obstacle minimum central gap margin)
    (A : ArrayBoundary P movie scale) (physical : Finset (Site 3))
    (hPhysical : physical ⊆ base.finsetCells)
    (hA : A.Fits (base.finsetCells \ physical) W.width)
    (hDisjoint : Disjoint (L.inputRegion ∪ L.outputRegion)
      (extrudedRegion movie W.lower W.width (physical ∪ A.footprintSupport)))
    (hFill : FiniteRegionTiling P (L.literalResidual (physical ∪ A.footprintSupport))) :
    PositiveArrayStage base.finsetCells A A
      (extrudedRegion movie W.lower W.width physical ∪ (L.inputRegion ∪ L.outputRegion)) W.lower W.width := by
  have hFit : A.Fits base.finsetCells W.width := fun p hp =>
    ⟨(hA p hp).1, (hA p hp).2.trans Finset.sdiff_subset⟩
  have hFull := A.below_union_above_eq_full_support W.lower W.width (fun p hp => (hA p hp).1)
  have hPhysArray : Disjoint physical A.footprintSupport := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    obtain ⟨p, hp, hy⟩ := Finset.mem_biUnion.mp hy
    exact (Finset.mem_sdiff.mp ((hA p hp).2 hy)).2 hx
  have hArrays : extrudedRegion movie W.lower W.width A.footprintSupport ⊆
      extrudedRegion movie W.lower W.width (physical ∪ A.footprintSupport) := by
    intro x hx
    obtain ⟨hl, hu, hs⟩ := (mem_extrudedRegion _ _ _ _ _).mp hx
    exact (mem_extrudedRegion _ _ _ _ _).mpr ⟨hl, hu, Finset.mem_union_right _ hs⟩
  refine ⟨hFit, hFit, Finset.union_subset ?_ L.regions_subset_slab, ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨hl, hu, hs⟩ := (mem_extrudedRegion _ _ _ _ _).mp hx
    exact (mem_extrudedRegion _ _ _ _ _).mpr ⟨hl, hu, hPhysical hs⟩
  · apply Finset.disjoint_left.mpr
    intro x hx hy
    obtain ⟨p, hp, hx⟩ := Finset.mem_biUnion.mp hx
    obtain ⟨q, hq, hy⟩ := Finset.mem_biUnion.mp hy
    have hl := (mem_extrudedRegion _ _ _ _ _).mp hx
    have hu := (mem_extrudedRegion _ _ _ _ _).mp hy
    by_cases he : p = q
    · subst q
      exact (not_lt_of_ge hu.1) hl.2.1
    · exact Finset.disjoint_left.mp (A.disjoint hp hq he) hl.2.2 hu.2.2
  · rw [hFull]
    exact Finset.disjoint_union_left.mpr
      ⟨extrudedRegion_disjoint movie W.lower W.width hPhysArray, hDisjoint.mono_right hArrays⟩
  · have hRead : L.literalResidual (physical ∪ A.footprintSupport) =
        extrudedRegion movie W.lower W.width base.finsetCells \
          ((extrudedRegion movie W.lower W.width physical ∪ (L.inputRegion ∪ L.outputRegion)) ∪
            (A.below W.lower ∪ A.above W.lower W.width)) := by
      rw [hFull]
      ext x
      simp only [literalResidual, Finset.mem_sdiff, Finset.mem_union, mem_extrudedRegion]
      tauto
    exact hRead ▸ hFill

end ContinuousRectangleTilings.ProjectedArray.LiteralMoviePorts.RecodingLayout
