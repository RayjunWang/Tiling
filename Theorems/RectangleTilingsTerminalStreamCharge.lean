import Theorems.RectangleTilingsCollectorBridgeNeutrality
import Theorems.RectangleTilingsScheduledStreamPhase
import Theorems.RectangleTilingsPeriodicProcessorDomain

/-! The original source charge transfers to the terminal clips through
periodic waiting and complementary recoding pairs. -/

set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ContinuousRectangleTilings

open scoped BigOperators

namespace PeriodicMovieClip

variable {P : Finset (Box 4)} {M : ℕ+} {movie : Fin 4}

theorem periodic_extrusion_charge_zero (hP : TwoAxisCondition P)
    (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)) (X : PeriodicMovieClip M movie)
    (start : ℤ) (height : ℕ) (hh : (M : ℕ) ∣ height) :
    finiteRegionCharge P (extrudedRegion movie start height X.footprint.finsetCells) = 0 := by
  have hs (R : Box 3) (hR : R ∈ deleteAxisPalette P movie) (j : Fin 3) :
      (R j : ℕ) ∣ (M : ℕ) := by
    obtain ⟨T, hT, rfl⟩ := Finset.mem_image.mp hR
    exact hM T hT (movie.succAbove j)
  have hq := (hP.deleteAxisPalette movie).finiteRegionCharge_periodicSide_three
    M hs X.footprint X.ordered X.normal X.periodic
  exact finiteRegionCharge_extruded_zero_of_projected_zero P movie start height
    (fun R hR => (hM R hR movie).trans hh) _ hq

end PeriodicMovieClip

namespace StraightMovieBridge

variable {P : Finset (Box 4)} {M : ℕ+} {movie : Fin 4}

theorem endpoint_charges_zero (hP : TwoAxisCondition P)
    (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)) (X : StraightMovieBridge M movie) :
    finiteRegionCharge P X.outgoing.movieCells + finiteRegionCharge P X.incoming.movieCells = 0 := by
  let F := X.outgoing.footprint.finsetCells
  let a := X.outgoing.start
  let w := X.outgoing.width
  let n := X.gap
  let b := X.arrivalWidth
  have hCut : a + ((w + n : ℕ) : ℤ) = X.arrival := by
    rw [Nat.cast_add, X.gap_cast, ← add_assoc]
    change X.cut + (X.arrival - X.cut) = X.arrival
    ring
  have hOuter := (extrudedRegion_append movie F a w n)
  have hInner := (extrudedRegion_append movie F a (w + n) b)
  rw [hCut, ← hOuter.2] at hInner
  have hd₁ : Disjoint X.outgoing.movieCells X.middle := hOuter.1
  have hd₂ : Disjoint (X.outgoing.movieCells ∪ X.middle) X.incoming.movieCells := hInner.1
  have hPeriod : (M : ℕ) ∣ (w + n) + b := by
    rw [show w + n + b = (w + b) + n by omega]
    exact dvd_add X.widths X.gap_dvd
  have hAll := X.outgoing.periodic_extrusion_charge_zero hP hM a ((w + n) + b) hPeriod
  rw [← X.exactCells] at hAll
  change finiteRegionCharge P ((X.outgoing.movieCells ∪ X.middle) ∪ X.incoming.movieCells) = 0 at hAll
  have hGap : finiteRegionCharge P X.middle = 0 :=
    X.outgoing.periodic_extrusion_charge_zero hP hM X.cut n X.gap_dvd
  rwa [finiteRegionCharge_union _ _ _ hd₂, finiteRegionCharge_union _ _ _ hd₁, hGap, add_zero] at hAll

end StraightMovieBridge

private theorem terminal_eq_neg_source {G : Type} [AddCommGroup G] (s i o t : G)
    (hsi : s + i = 0) (hio : i + o = 0) (hot : o + t = 0) : s + t = 0 := by
  linear_combination (norm := abel) hsi - hio + hot

/-- Each lane may arrive directly or through one complementary recoding.
The phase sorter therefore receives exactly zero true charge. -/
theorem terminalStreamFamily_charge_zero {P : Finset (Box 4)} {M : ℕ+} {movie : Fin 4}
    {ι : Type} (I : Finset ι) (source terminal : ι → PeriodicMovieClip M movie)
    (hSDis : (I : Set ι).PairwiseDisjoint fun p => (source p).movieCells)
    (hTDis : (I : Set ι).PairwiseDisjoint fun p => (terminal p).movieCells)
    (hZero : finiteRegionCharge P (I.biUnion fun p => (source p).movieCells) = 0)
    (hJoin : ∀ p ∈ I,
      finiteRegionCharge P (source p).movieCells + finiteRegionCharge P (terminal p).movieCells = 0 ∨
      ∃ incoming outgoing : PeriodicMovieClip M movie,
        finiteRegionCharge P (source p).movieCells + finiteRegionCharge P incoming.movieCells = 0 ∧
        finiteRegionCharge P incoming.movieCells + finiteRegionCharge P outgoing.movieCells = 0 ∧
        finiteRegionCharge P outgoing.movieCells + finiteRegionCharge P (terminal p).movieCells = 0) :
    finiteRegionCharge P (I.biUnion fun p => (terminal p).movieCells) = 0 := by
  have hsum (X : ι → PeriodicMovieClip M movie)
      (hX : (I : Set ι).PairwiseDisjoint fun p => (X p).movieCells) :
      finiteRegionCharge P (I.biUnion fun p => (X p).movieCells) =
        ∑ p ∈ I, finiteRegionCharge P (X p).movieCells := by
    unfold finiteRegionCharge
    exact Finset.sum_biUnion hX
  have hTogether : finiteRegionCharge P (I.biUnion fun p => (source p).movieCells) +
      finiteRegionCharge P (I.biUnion fun p => (terminal p).movieCells) = 0 := by
    rw [hsum source hSDis, hsum terminal hTDis, ← Finset.sum_add_distrib]
    apply Finset.sum_eq_zero
    intro p hp
    rcases hJoin p hp with hDirect | ⟨incoming, outgoing, h₁, h₂, h₃⟩
    · exact hDirect
    · exact terminal_eq_neg_source _ _ _ _ h₁ h₂ h₃
  rwa [hZero, zero_add] at hTogether

end ContinuousRectangleTilings
