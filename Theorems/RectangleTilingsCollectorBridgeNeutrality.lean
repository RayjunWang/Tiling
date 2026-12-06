import Theorems.RectangleTilingsTwoEndedCollector
import Theorems.RectangleTilingsLiteralCollectorClosure

/-! Balance the actual terminal clips after removing whole period waiting lanes. -/

set_option autoImplicit false
set_option maxHeartbeats 2100000
noncomputable section

namespace ContinuousRectangleTilings

/-- A straight waiting lane of arbitrary period-divisible movie height
tiles positively while preserving its exact long normal interval. -/
theorem TwoAxisCondition.exists_periodic_waitingClips_positive {P : Finset (Box 4)}
    (hP : TwoAxisCondition P) (movie : Fin 4) :
    ∃ minimum : ℕ, 0 < minimum ∧ ∀ (M : ℕ+)
      (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)) (X : PeriodicMovieClip M movie),
      (∀ j ≠ X.normal, (minimum : ℤ) ≤ X.footprint.upper j - X.footprint.lower j) →
      ∀ (start : ℤ) (height : ℕ), (M : ℕ) ∣ height →
      FiniteRegionTiling P (extrudedRegion movie start height X.footprint.finsetCells) := by
  have localFill (j : Fin 3) :=
    hP.exists_streamClipBridge_four movie (movie.succAbove j) (Fin.succAbove_ne _ _)
  let minimum := (Finset.univ.sup fun j : Fin 3 => (localFill j).choose) + 1
  refine ⟨minimum, Nat.succ_pos _, ?_⟩
  intro M hM X hWide start height hHeight
  let i := X.normal
  have hSmall : ((localFill i).choose : ℤ) ≤ minimum := Int.ofNat_le.mpr
    ((Finset.le_sup (f := fun j => (localFill j).choose) (Finset.mem_univ i)).trans (Nat.le_succ _))
  have hW (j : Fin 3) (hj : movie.succAbove j ≠ movie.succAbove i) :
      ((localFill i).choose : ℤ) ≤ X.footprint.upper j - X.footprint.lower j :=
    hSmall.trans (hWide j (fun he => hj (congrArg movie.succAbove he)))
  have hN (j : Fin 3) (hj : movie.succAbove j = movie.succAbove i) :
      (M : ℤ) ∣ X.footprint.upper j - X.footprint.lower j := by
    have he : j = X.normal := Fin.succAbove_right_injective hj
    subst j
    exact X.periodic
  have res := (localFill i).choose_spec.2 M hM X.footprint X.ordered hW hN
    start 0 height 0 hHeight (by simp)
  have hEmpty (z : ℤ) : extrudedRegion movie z 0 X.footprint.finsetCells = ∅ := by
    ext u
    rw [mem_extrudedRegion]
    simp only [Nat.cast_zero, add_zero, Finset.notMem_empty, iff_false]
    rintro ⟨hl, hu, _⟩
    omega
  simpa only [hEmpty, Finset.empty_union, Finset.union_empty] using res.2.2

/-- Whole period waiting lanes have zero charge. Hence the actual
terminal clips already balance before their local processors are built. -/
theorem collectorTerminalClips_charge_zero {P : Finset (Box 4)}
    (whole done tails rawCollector waiting target : Finset (Site 4))
    (hCover : (done ∪ tails) ∪ rawCollector = whole)
    (hDoneTail : Disjoint done tails)
    (hOutside : Disjoint (done ∪ tails) rawCollector)
    (hBridge : Disjoint tails (waiting ∪ target))
    (hWaiting : Disjoint waiting target)
    (hZero : finiteRegionCharge P whole = 0)
    (hRaw : finiteRegionCharge P rawCollector = 0)
    (hDone : FiniteRegionTiling P done)
    (hWaitTile : FiniteRegionTiling P waiting)
    (hJoins : FiniteRegionTiling P (tails ∪ (waiting ∪ target))) :
    finiteRegionCharge P target = 0 := by
  have hc := collectorPortCharge_of_outside_tiling whole done tails rawCollector (waiting ∪ target)
    hCover hDoneTail hOutside hBridge hZero hRaw hDone hJoins
  rwa [finiteRegionCharge_union _ _ _ hWaiting, hWaitTile.charge_eq_zero, zero_add] at hc

end ContinuousRectangleTilings
