import Theorems.RectangleTilingsRightEdgeStageSources
import Theorems.RectangleTilingsEventRunRelease
import Theorems.RectangleTilingsStartingCollarFamilyCharge
import Theorems.RectangleTilingsStationaryEnclosureAnnuli

/-! Release complete run wrappers and account for the temporary native
source and fixed lanes in the true projected parking charge. -/

set_option autoImplicit false
set_option maxHeartbeats 5100000
noncomputable section

namespace ContinuousRectangleTilings

open ProjectedArray
open scoped Classical BigOperators

theorem PeriodicMovieClip.footprint_neutral {P : Finset (Box 4)} {M : ℕ+} {movie : Fin 4}
    (X : PeriodicMovieClip M movie) (hP : TwoAxisCondition P)
    (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)) :
    finiteRegionCharge (deleteAxisPalette P movie) X.footprint.finsetCells = 0 := by
  have hSides (T : Box 3) (hT : T ∈ deleteAxisPalette P movie) (j : Fin 3) :
      (T j : ℕ) ∣ (M : ℕ) := by
    obtain ⟨R, hR, rfl⟩ := Finset.mem_image.mp hT
    exact hM R hR (movie.succAbove j)
  exact (hP.deleteAxisPalette movie).latticeBoxCharge_zero_of_one_multiple_side_three M hSides
    X.footprint X.ordered X.normal X.periodic

theorem PeriodicMovieClip.footprints_neutral {P : Finset (Box 4)} {M : ℕ+} {movie : Fin 4}
    {ι : Type} (I : Finset ι) (X : ι → PeriodicMovieClip M movie) (hP : TwoAxisCondition P)
    (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ))
    (hApart : (I : Set ι).PairwiseDisjoint fun p => (X p).footprint.finsetCells) :
    finiteRegionCharge (deleteAxisPalette P movie) (I.biUnion fun p => (X p).footprint.finsetCells) = 0 := by
  rw [finiteRegionCharge_biUnion_disjoint _ _ _ hApart]
  exact Finset.sum_eq_zero (fun p _ => (X p).footprint_neutral hP hM)

theorem ProjectedArray.RightEdgeStageSource.restore_projected_charge
    {P : Finset (Box 4)} {movie : Fin 4} {scale : ℕ} {M : ℕ+} {edge : ℤ}
    {base : Finset (Site 3)} {world : Finset (Site 4)} {held : ArrayBoundary P movie scale}
    (source : RightEdgeStageSource M base world held edge)
    (native extra : Finset (Site 3))
    (hMask : maskedMovieSlice movie (edge - 1) world base = native ∪ extra)
    (hExtra : extra ⊆ base \ (native ∪ held.footprintSupport))
    (hZero : finiteRegionCharge (deleteAxisPalette P movie) extra = 0) :
    finiteRegionCharge (deleteAxisPalette P movie) (base \ (native ∪ held.footprintSupport)) = 0 := by
  obtain ⟨_, _, hTile⟩ := source.projected_seed
  rw [hMask] at hTile
  have hRead : base \ (native ∪ held.footprintSupport) =
      (base \ ((native ∪ extra) ∪ held.footprintSupport)) ∪ extra := by
    ext x
    have hx := fun he : x ∈ extra => Finset.mem_sdiff.mp (hExtra he)
    simp only [Finset.mem_union, Finset.mem_sdiff] at hx ⊢
    tauto
  have hApart : Disjoint (base \ ((native ∪ extra) ∪ held.footprintSupport)) extra := by
    apply Finset.disjoint_left.mpr
    intro x hf he
    exact (Finset.mem_sdiff.mp hf).2 (Finset.mem_union_left _ (Finset.mem_union_right _ he))
  rw [hRead, finiteRegionCharge_union _ _ _ hApart, hTile.charge_eq_zero, hZero, zero_add]

end ContinuousRectangleTilings
