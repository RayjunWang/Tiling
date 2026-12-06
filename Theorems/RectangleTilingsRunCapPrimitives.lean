import Theorems.RectangleTilingsCapCollarPrimitives
import Theorems.RectangleTilingsRunCapAnnulus

/-! Long run collars participate in the common cap inventory without
generating any extra movie ports. -/

set_option autoImplicit false

noncomputable section

namespace ContinuousRectangleTilings

open ProjectedArray

/-- A positive neutral collar can be supplied entirely as direct
filling. The joint cap compiler then reserves its exact inner box. -/
def CapCollarPrimitives.of_directShell {P : Finset (Box 4)} {M : ℕ+}
    {movie : Fin 4} {start : ℤ} {height : ℕ} {radius space : ℤ}
    (outer inner : HalfOpenLatticeBox 3)
    (hTile : FiniteRegionTiling P (extrudedRegion movie start height (outer.finsetCells \ inner.finsetCells)))
    (hZero : finiteRegionCharge (periodPalette M) (outer.finsetCells \ inner.finsetCells) = 0) :
    CapCollarPrimitives P M movie start height radius space outer inner where
  count := 0
  count_le := Nat.zero_le _
  box := Fin.elim0
  normal := Fin.elim0
  side := Fin.elim0
  side_available := fun p => Fin.elim0 p
  normal_bounds := fun p => Fin.elim0 p
  baseline := Fin.elim0
  normal_pos := fun p => Fin.elim0 p
  periodic := fun p => Fin.elim0 p
  baselines := fun p => Fin.elim0 p
  clear := fun p => Fin.elim0 p
  disjoint := fun p => Fin.elim0 p
  direct := outer.finsetCells \ inner.finsetCells
  directDisjoint := by simp
  cover := by simp
  positive := hTile
  charge := hZero

theorem TwoAxisCondition.exists_runCapCollarPrimitives_four {P : Finset (Box 4)}
    (hP : TwoAxisCondition P) (M : ℕ+) (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)) :
    ∃ cutoff : ℕ, ∀ (movie : Fin 4) (start : ℤ) (height : ℕ) (radius space : ℤ)
      (normal : Fin 3) (outer inner : HalfOpenLatticeBox 3),
      cutoff ≤ height → inner.IsNestedIn outer →
      (∀ i, (cutoff : ℤ) ≤ inner.upper i - inner.lower i) →
      (∀ i, inner.lower i - outer.lower i = 0 ∨ (cutoff : ℤ) ≤ inner.lower i - outer.lower i) →
      (∀ i, outer.upper i - inner.upper i = 0 ∨ (cutoff : ℤ) ≤ outer.upper i - inner.upper i) →
      (∀ i, (M : ℤ) ∣ inner.upper i - inner.lower i) →
      (∀ i ≠ normal, (M : ℤ) ∣ outer.upper i - outer.lower i) →
      ∃ S : CapCollarPrimitives P M movie start height radius space outer inner, S.count = 0 := by
  obtain ⟨cutoff, tile⟩ := hP.exists_positive_runCapAnnulus_four M hM
  refine ⟨cutoff, ?_⟩
  intro movie start height radius space normal outer inner hHeight hNested hWidth hLo hHi hI hO
  have hIord (j : Fin 3) : inner.lower j ≤ inner.upper j := (hNested j).2.1
  have hOord (j : Fin 3) : outer.lower j ≤ outer.upper j :=
    (hNested j).1.trans ((hIord j).trans (hNested j).2.2)
  obtain ⟨j, hj⟩ := exists_ne normal
  have hPi := (periodPalette_twoAxisCondition M).finiteRegionCharge_periodicSide_three M
    (periodPalette_side_dvd M) inner hIord j (hI j)
  have hPo := (periodPalette_twoAxisCondition M).finiteRegionCharge_periodicSide_three M
    (periodPalette_side_dvd M) outer hOord j (hO j hj)
  have hZero : finiteRegionCharge (periodPalette M) (outer.finsetCells \ inner.finsetCells) = 0 := by
    rw [finiteRegionCharge_sdiff_of_subset _ _ _ hNested.finsetCells_subset, hPo, hPi, sub_zero]
  exact ⟨CapCollarPrimitives.of_directShell outer inner
    (tile movie start height normal outer inner hHeight hNested hWidth hLo hHi hI hO) hZero, rfl⟩

end ContinuousRectangleTilings

