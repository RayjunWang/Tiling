import Theorems.RectangleTilingsRunCapPrimitives

/-! Read direct cap shells from their independently chosen positive fills. -/

set_option autoImplicit false

noncomputable section

namespace ContinuousRectangleTilings

open ProjectedArray

theorem periodPalette_charge_nested_periodicShell (M : ℕ+)
    (outer inner : HalfOpenLatticeBox 3) (hNested : inner.IsNestedIn outer)
    (hInner : ∃ j, (M : ℤ) ∣ inner.upper j - inner.lower j)
    (hOuter : ∃ j, (M : ℤ) ∣ outer.upper j - outer.lower j) :
    finiteRegionCharge (periodPalette M) (outer.finsetCells \ inner.finsetCells) = 0 := by
  obtain ⟨i, hi⟩ := hInner
  obtain ⟨j, hj⟩ := hOuter
  have hIn := (periodPalette_twoAxisCondition M).finiteRegionCharge_periodicSide_three M
    (periodPalette_side_dvd M) inner (fun k => (hNested k).2.1) i hi
  have hOut := (periodPalette_twoAxisCondition M).finiteRegionCharge_periodicSide_three M
    (periodPalette_side_dvd M) outer
    (fun k => (hNested k).1.trans ((hNested k).2.1.trans (hNested k).2.2)) j hj
  rw [finiteRegionCharge_sdiff_of_subset _ _ _ hNested.finsetCells_subset, hIn, hOut, sub_zero]

/-- A positive cap shell with periodic inner and outer charges contributes
an exact direct piece to the joint cap, with no source labels. -/
def CapCollarPrimitives.of_periodicShell {P : Finset (Box 4)} {M : ℕ+}
    {movie : Fin 4} {start : ℤ} {height : ℕ} {radius space : ℤ}
    (outer inner : HalfOpenLatticeBox 3) (hNested : inner.IsNestedIn outer)
    (hInner : ∃ j, (M : ℤ) ∣ inner.upper j - inner.lower j)
    (hOuter : ∃ j, (M : ℤ) ∣ outer.upper j - outer.lower j)
    (hTile : FiniteRegionTiling P (extrudedRegion movie start height (outer.finsetCells \ inner.finsetCells))) :
    CapCollarPrimitives P M movie start height radius space outer inner :=
  CapCollarPrimitives.of_directShell outer inner hTile
    (periodPalette_charge_nested_periodicShell M outer inner hNested hInner hOuter)

@[simp] theorem CapCollarPrimitives.of_periodicShell_count {P : Finset (Box 4)} {M : ℕ+}
    {movie : Fin 4} {start : ℤ} {height : ℕ} {radius space : ℤ}
    (outer inner : HalfOpenLatticeBox 3) (hNested : inner.IsNestedIn outer)
    (hInner : ∃ j, (M : ℤ) ∣ inner.upper j - inner.lower j)
    (hOuter : ∃ j, (M : ℤ) ∣ outer.upper j - outer.lower j)
    (hTile : FiniteRegionTiling P (extrudedRegion movie start height (outer.finsetCells \ inner.finsetCells))) :
    (CapCollarPrimitives.of_periodicShell (M := M) (radius := radius) (space := space) outer inner hNested
      hInner hOuter hTile).count = 0 := rfl

end ContinuousRectangleTilings

