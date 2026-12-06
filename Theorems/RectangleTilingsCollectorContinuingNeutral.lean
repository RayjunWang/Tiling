import Theorems.RectangleTilingsCollectorResidualAssembly
import Theorems.RectangleTilingsTerminalStreamCharge
import Theorems.RectangleTilingsMachineProjectedStationary

/-! The exact continuing lanes on any collector slot can be held as
stationary physical holes without changing the projected charge. -/

set_option autoImplicit false
set_option maxHeartbeats 2300000

namespace ContinuousRectangleTilings

open ProjectedArray

theorem PeriodicMovieClip.footprint_charge_zero {P : Finset (Box 4)} {M : ℕ+} {movie : Fin 4}
    (C : PeriodicMovieClip M movie) (hP : TwoAxisCondition P)
    (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)) :
    finiteRegionCharge (deleteAxisPalette P movie) C.footprint.finsetCells = 0 := by
  have hSides (Q : Box 3) (hQ : Q ∈ deleteAxisPalette P movie) (j : Fin 3) :
      (Q j : ℕ) ∣ (M : ℕ) := by
    obtain ⟨R, hR, rfl⟩ := Finset.mem_image.mp hQ
    exact hM R hR (movie.succAbove j)
  exact (hP.deleteAxisPalette movie).finiteRegionCharge_periodicSide_three M hSides C.footprint
    C.ordered C.normal C.periodic

namespace StraightMovieBridge

theorem continuingCollectorLanes_projected_neutral {P : Finset (Box 4)} {M : ℕ+} {movie : Fin 4}
    (hP : TwoAxisCondition P) (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ))
    {ι κ : Type} (J : Finset ι) (X : ι → StraightMovieBridge M movie) (receive : ι → ℕ)
    (K : Finset κ) (Y : κ → StraightMovieBridge M movie) (emit : κ → ℕ)
    (base physical : Finset (Site 3))
    (hRaw : finiteRegionCharge (deleteAxisPalette P movie) (base \ physical) = 0)
    (hJ : ∀ p ∈ J, (X p).outgoing.footprint.finsetCells ⊆ base \ physical)
    (hK : ∀ p ∈ K, (Y p).outgoing.footprint.finsetCells ⊆ base \ physical)
    (hSepJ : (J : Set ι).PairwiseDisjoint fun p => (X p).outgoing.footprint.finsetCells)
    (hSepK : (K : Set κ).PairwiseDisjoint fun p => (Y p).outgoing.footprint.finsetCells)
    (hCross : ∀ p ∈ J, ∀ q ∈ K, Disjoint (X p).outgoing.footprint.finsetCells (Y q).outgoing.footprint.finsetCells)
    (k : ℕ) :
    finiteRegionCharge (deleteAxisPalette P movie)
      (base \ (physical ∪ continuingCollectorLanes J X receive K Y emit k)) = 0 := by
  classical
  let J' := J.filter fun p => k < receive p
  let K' := K.filter fun p => emit p < k
  let A := J'.biUnion fun p => (X p).outgoing.footprint.finsetCells
  let B := K'.biUnion fun p => (Y p).outgoing.footprint.finsetCells
  have hF : A ∪ B ⊆ base \ physical :=
    Finset.union_subset (Finset.biUnion_subset.mpr fun p hp => hJ p (Finset.mem_filter.mp hp).1)
      (Finset.biUnion_subset.mpr fun p hp => hK p (Finset.mem_filter.mp hp).1)
  have hA : finiteRegionCharge (deleteAxisPalette P movie) A = 0 := by
    unfold A finiteRegionCharge
    rw [Finset.sum_biUnion (fun _ hp _ hq hne => hSepJ (Finset.mem_filter.mp hp).1 (Finset.mem_filter.mp hq).1 hne)]
    apply Finset.sum_eq_zero
    intro p _
    exact (X p).outgoing.footprint_charge_zero hP hM
  have hB : finiteRegionCharge (deleteAxisPalette P movie) B = 0 := by
    unfold B finiteRegionCharge
    rw [Finset.sum_biUnion (fun _ hp _ hq hne => hSepK (Finset.mem_filter.mp hp).1 (Finset.mem_filter.mp hq).1 hne)]
    apply Finset.sum_eq_zero
    intro p _
    exact (Y p).outgoing.footprint_charge_zero hP hM
  have hAB : Disjoint A B := by
    apply Finset.disjoint_left.mpr
    intro u hu hv
    obtain ⟨p, hp, hu⟩ := Finset.mem_biUnion.mp hu
    obtain ⟨q, hq, hv⟩ := Finset.mem_biUnion.mp hv
    exact Finset.disjoint_left.mp (hCross p (Finset.mem_filter.mp hp).1 q (Finset.mem_filter.mp hq).1) hu hv
  have hRead : base \ (physical ∪ continuingCollectorLanes J X receive K Y emit k) =
      (base \ physical) \ (A ∪ B) := by
    ext u
    simp only [continuingCollectorLanes, J', K', A, B, Finset.mem_sdiff, Finset.mem_union]
    tauto
  rw [hRead, finiteRegionCharge_sdiff_of_subset _ _ _ hF, hRaw,
    finiteRegionCharge_union _ _ _ hAB, hA, hB, add_zero, sub_zero]

end StraightMovieBridge
end ContinuousRectangleTilings

