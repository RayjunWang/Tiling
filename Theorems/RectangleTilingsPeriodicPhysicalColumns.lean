import Theorems.RectangleTilingsBoundedPhysicalHoleFiller
import Theorems.RectangleTilingsLongHoleExport
import Theorems.RectangleTilingsProjectedSliceBalance

/-! Positive periodic stages through bounded physical columns. -/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

open BoundedHoleSchedule

/-- A stationary slab inherits exact neutrality from a literal slice of
the full punctured region. Its full-height rectangular columns remain
unchanged when the projected positive tiling is lifted. -/
theorem TwoAxisCondition.exists_periodic_boundedPhysicalColumns_four {P : Finset (Box 4)}
    (hP : TwoAxisCondition P) (i : Fin 4) :
    ∃ D : ℕ, 0 < D ∧ ∀ (M : ℕ+) (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)),
      D ≤ (M : ℕ) → ∃ minimum : ℕ, 0 < minimum ∧ ∀ countBound bound : ℕ,
      ∃ margin gap room : ℕ, ∀ {ι : Type} [DecidableEq ι]
        (base : HalfOpenLatticeBox 2) (ports : Finset ι) (Q : ι → HalfOpenLatticeBox 3)
        (baseStart : ℤ) (baseHeight : ℕ) (start : ℤ) (height : ℕ),
      (∀ j, (room : ℤ) ≤ base.upper j - base.lower j) → room ≤ baseHeight → ports.card ≤ countBound →
      Geometry minimum bound margin (gap : ℤ) baseStart baseHeight base ports Q →
      (M : ℕ) ∣ height →
      let B := tailPrismCells baseStart baseHeight base.finsetCells
      let F := B \ ports.biUnion (fun p => (Q p).finsetCells)
      ∀ (whole : Finset (Site 4)) (z : ℤ),
      finiteRegionCharge P whole = 0 → projectedRegionSlice i z whole = F →
      FiniteRegionTiling P (extrudedRegion i start height B \
        ports.biUnion (fun p => (extrudedBox i start height (Q p)).finsetCells)) := by
  obtain ⟨D, hD, fill⟩ := (hP.deleteAxisPalette i).exists_boundedPhysicalHoleFiller_three
  refine ⟨D, hD, fun M hM hDM => ?_⟩
  have hProjected (R : Box 3) (hR : R ∈ ContinuousRectangleTilings.deleteAxisPalette P i)
      (j : Fin 3) : (R j : ℕ) ∣ (M : ℕ) := by
    obtain ⟨S, hS, rfl⟩ := Finset.mem_image.mp hR
    exact hM S hS (i.succAbove j)
  obtain ⟨minimum, hMinimum, fill⟩ := fill M hProjected hDM
  refine ⟨minimum, hMinimum, fun countBound bound => ?_⟩
  obtain ⟨margin, gap, room, fill⟩ := fill countBound bound
  refine ⟨margin, gap, room, ?_⟩
  intro ι inst base ports Q baseStart baseHeight start height hWidth hHeight hCount hGeom hPeriod
    B F whole z hZero hSlice
  have hProjCharge : finiteRegionCharge (ContinuousRectangleTilings.deleteAxisPalette P i) F = 0 := by
    rw [← hSlice]
    exact finiteRegionCharge_projectedSlice_eq_zero P i z whole hZero
  have hTile := fill base ports Q baseStart baseHeight hWidth hHeight hCount hGeom hProjCharge
  have hLift := hTile.extruded i start height fun R hR => (hM R hR i).trans hPeriod
  change FiniteRegionTiling P (extrudedRegion i start height F) at hLift
  have hHoles : ports.biUnion (fun p => (extrudedBox i start height (Q p)).finsetCells) =
      extrudedRegion i start height (ports.biUnion fun p => (Q p).finsetCells) := by
    rw [extrudedRegion_biUnion]
    apply Finset.biUnion_congr rfl
    intro p _
    exact (extrudedRegion_box _ _ _ _).symm
  rw [hHoles, ← extrudedRegion_sdiff_set]
  exact hLift

end ContinuousRectangleTilings
