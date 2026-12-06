import Theorems.RectangleTilingsOnlineParkedCatalogue

/-! Periodic stationary waits add no true charge to the real outside
reserve. The only retained charge is the original birth-output charge. -/

set_option autoImplicit false
set_option maxHeartbeats 2800000
noncomputable section

namespace ContinuousRectangleTilings.OnlineParkedLedger

open scoped BigOperators Classical

theorem bridge_outside_readback {M : ℕ+} {movie : Fin 4} (X : StraightMovieBridge M movie)
    (start finish : ℤ) (hStart : start ≤ X.outgoing.start) (hEnd : X.cut ≤ finish)
    (hArrival : finish ≤ X.arrival) :
    X.cells.filter (fun u => start ≤ u movie ∧ u movie < finish) =
      X.outgoing.movieCells ∪ extrudedRegion movie X.cut (finish - X.cut).toNat X.outgoing.footprint.finsetCells := by
  have hWidth : ((finish - X.cut).toNat : ℤ) = finish - X.cut := Int.toNat_of_nonneg (sub_nonneg.mpr hEnd)
  ext u
  simp only [Finset.mem_filter, X.movieCells_mem, Finset.mem_union,
    PeriodicMovieClip.movieCells, mem_extrudedRegion, hWidth]
  constructor
  · rintro ⟨⟨hl, hu, hs⟩, hwl, hwu⟩
    by_cases h : u movie < X.cut
    · exact Or.inl ⟨hl, h, hs⟩
    · exact Or.inr ⟨by omega, by omega, hs⟩
  · rintro (⟨hl, hu, hs⟩ | ⟨hl, hu, hs⟩)
    · change u movie < X.cut at hu
      exact ⟨⟨hl, by omega, hs⟩, hStart.trans hl, by omega⟩
    · have hCut : X.outgoing.start + (X.outgoing.width : ℤ) = X.cut := rfl
      exact ⟨⟨by omega, by omega, hs⟩, by omega, by omega⟩

theorem bridge_outside_trueCharge {P : Finset (Box 4)} {M : ℕ+} {movie : Fin 4}
    (hP : TwoAxisCondition P) (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ))
    (X : StraightMovieBridge M movie) (start finish : ℤ)
    (hStart : start ≤ X.outgoing.start) (hEnd : X.cut ≤ finish) (hArrival : finish ≤ X.arrival)
    (hPhase : X.cut ≡ finish [ZMOD (M : ℤ)]) :
    finiteRegionCharge P (X.cells.filter (fun u => start ≤ u movie ∧ u movie < finish)) =
      finiteRegionCharge P X.outgoing.movieCells := by
  rw [bridge_outside_readback X start finish hStart hEnd hArrival]
  have hPeriod : (M : ℕ) ∣ (finish - X.cut).toNat := by
    apply Int.natCast_dvd_natCast.mp
    rw [Int.toNat_of_nonneg (sub_nonneg.mpr hEnd)]
    exact Int.modEq_iff_dvd.mp hPhase
  have hd : Disjoint X.outgoing.movieCells
      (extrudedRegion movie X.cut (finish - X.cut).toNat X.outgoing.footprint.finsetCells) := by
    apply Finset.disjoint_left.mpr
    intro u hu hv
    have hu := (mem_extrudedRegion _ _ _ _ _).mp hu
    have hv := (mem_extrudedRegion _ _ _ _ _).mp hv
    have ht : u movie < X.cut := hu.2.1
    omega
  rw [finiteRegionCharge_union _ _ _ hd,
    X.outgoing.periodic_extrusion_charge_zero hP hM X.cut _ hPeriod, add_zero]

variable {ι : Type} [Fintype ι] {P : Finset (Box 4)} {M : ℕ+} {movie : Fin 4} {start finish : ℤ}
    (C : LiteralMovieChronology start finish M) (birth : ι → Fin C.count)
    (X : ι → StraightMovieBridge M movie)

theorem family_reserve_trueCharge
    (hP : TwoAxisCondition P) (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ))
    (hBornStart : ∀ p, (C.cell (birth p).val).lower ≤ (X p).outgoing.start)
    (hCut : ∀ p, (X p).cut = C.cut ((birth p).val + 1))
    (hArrival : ∀ p, finish ≤ (X p).arrival)
    (hApart : Pairwise fun p q => Disjoint (X p).outgoing.footprint.finsetCells (X q).outgoing.footprint.finsetCells) :
    finiteRegionCharge P ((Finset.univ.biUnion fun p => (X p).cells).filter
        (fun u => start ≤ u movie ∧ u movie < finish)) =
      finiteRegionCharge P (Finset.univ.biUnion fun p => (X p).outgoing.movieCells) := by
  let clip (p : ι) := (X p).cells.filter (fun u => start ≤ u movie ∧ u movie < finish)
  have hUnion : (Finset.univ.biUnion fun p => (X p).cells).filter
      (fun u => start ≤ u movie ∧ u movie < finish) = Finset.univ.biUnion clip := by
    ext u
    simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_univ, true_and, clip]
    constructor
    · rintro ⟨⟨p, hp⟩, hl, hh⟩
      exact ⟨p, hp, hl, hh⟩
    · rintro ⟨p, hp, hl, hh⟩
      exact ⟨⟨p, hp⟩, hl, hh⟩
  have hClip : ((Finset.univ : Finset ι) : Set ι).PairwiseDisjoint clip := by
    intro p _ q _ hpq
    exact ((X p).disjoint_of_lane_disjoint (X q) (hApart hpq)).mono
      (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  have hSource : ((Finset.univ : Finset ι) : Set ι).PairwiseDisjoint (fun p => (X p).outgoing.movieCells) := by
    intro p _ q _ hpq
    apply Finset.disjoint_left.mpr
    intro u hu hv
    exact Finset.disjoint_left.mp (hApart hpq) ((mem_extrudedRegion _ _ _ _ _).mp hu).2.2
      ((mem_extrudedRegion _ _ _ _ _).mp hv).2.2
  rw [hUnion]
  have hSumL : finiteRegionCharge P (Finset.univ.biUnion clip) = ∑ p : ι, finiteRegionCharge P (clip p) := by
    unfold finiteRegionCharge
    exact Finset.sum_biUnion hClip
  have hSumR : finiteRegionCharge P (Finset.univ.biUnion fun p => (X p).outgoing.movieCells) =
      ∑ p : ι, finiteRegionCharge P (X p).outgoing.movieCells := by
    unfold finiteRegionCharge
    exact Finset.sum_biUnion hSource
  rw [hSumL, hSumR]
  apply Finset.sum_congr rfl
  intro p _
  have hStart := (C.cell_bounds (birth p).isLt).1.trans (hBornStart p)
  have hEnd : (X p).cut ≤ finish := by
    rw [hCut p]
    exact (C.cut_mono (Nat.succ_le_of_lt (birth p).isLt) le_rfl).trans C.final.le
  have hPhase : (X p).cut ≡ finish [ZMOD (M : ℤ)] := by
    rw [hCut p]
    simpa only [C.final] using
      (C.phase _ (Nat.succ_le_of_lt (birth p).isLt)).trans (C.phase _ le_rfl).symm
  exact bridge_outside_trueCharge hP hM (X p) start finish hStart hEnd (hArrival p) hPhase

end ContinuousRectangleTilings.OnlineParkedLedger
