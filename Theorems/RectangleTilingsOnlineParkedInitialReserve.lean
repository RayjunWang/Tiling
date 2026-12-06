import Theorems.RectangleTilingsOnlineParkedTrueCharge

/-! Already parked initial lanes remain stationary through every online
cell. They are not assigned an artificial birth cell. -/

set_option autoImplicit false
set_option maxHeartbeats 2600000
noncomputable section

namespace ContinuousRectangleTilings.OnlineParkedLedger

open scoped BigOperators Classical

theorem sigma_bornKeys_card {N : ℕ} (β : Fin N → Type) [∀ k, Fintype (β k)]
    (k : ℕ) (hk : k < N) :
    (bornKeys (fun p : Σ j, β j => p.1) k).card = Fintype.card (β ⟨k, hk⟩) := by
  let e : {p : Σ j, β j // p.1.val = k} ≃ β ⟨k, hk⟩ :=
    (Equiv.subtypeEquivRight (fun p : Σ j, β j => (Fin.ext_iff : p.1 = ⟨k, hk⟩ ↔ p.1.val = k).symm)).trans
      (Equiv.sigmaSubtype (β := β) (⟨k, hk⟩ : Fin N))
  have h := Fintype.card_congr e
  simpa only [Fintype.card_subtype, bornKeys] using h

theorem through_family_readback {κ : Type} [Fintype κ] {M : ℕ+} {movie : Fin 4}
    (X : κ → StraightMovieBridge M movie) (start : ℤ) (height : ℕ)
    (hLo : ∀ p, (X p).cut ≤ start) (hHi : ∀ p, start + (height : ℤ) ≤ (X p).arrival) :
    (Finset.univ.biUnion fun p => (X p).cells).filter
        (fun u => start ≤ u movie ∧ u movie < start + (height : ℤ)) =
      extrudedRegion movie start height (Finset.univ.biUnion fun p => (X p).outgoing.footprint.finsetCells) := by
  rw [Finset.filter_biUnion, extrudedRegion_biUnion]
  exact Finset.biUnion_congr rfl (fun p _ => (X p).through_readback start height (hLo p) (hHi p))

variable {ι κ : Type} [Fintype ι] [Fintype κ] {M : ℕ+} {movie : Fin 4} {start finish : ℤ}
    (C : LiteralMovieChronology start finish M) (birth : ι → Fin C.count)
    (initial : κ → StraightMovieBridge M movie) (X : ι → StraightMovieBridge M movie)

theorem initial_and_born_cell_readback
    (hInitialCut : ∀ p, (initial p).cut ≤ start) (hInitialArrival : ∀ p, finish ≤ (initial p).arrival)
    (hBornStart : ∀ p, (C.cell (birth p).val).lower ≤ (X p).outgoing.start)
    (hCut : ∀ p, (X p).cut = C.cut ((birth p).val + 1))
    (hArrival : ∀ p, finish ≤ (X p).arrival)
    (k : ℕ) (hk : k < C.count) :
    ((Finset.univ.biUnion fun p => (initial p).cells) ∪ (Finset.univ.biUnion fun p => (X p).cells)).filter
        (fun u => (C.cell k).lower ≤ u movie ∧ u movie < (C.cell k).upper) =
      extrudedRegion movie (C.cell k).lower (C.cell k).width
        ((Finset.univ.biUnion fun p => (initial p).outgoing.footprint.finsetCells) ∪
          (activeKeys birth k).biUnion (fun p => (X p).outgoing.footprint.finsetCells)) ∪
      (bornKeys birth k).biUnion (fun p => (X p).outgoing.movieCells) := by
  have hWidth : (C.cell k).lower + ((C.cell k).width : ℤ) = (C.cell k).upper := by
    have hw := (C.cell k).width_cast
    omega
  have hInitial := through_family_readback initial (C.cell k).lower (C.cell k).width
    (fun p => (hInitialCut p).trans (C.cell_bounds hk).1)
    (fun p => by rw [hWidth]; exact (C.cell_bounds hk).2.trans (hInitialArrival p))
  rw [hWidth] at hInitial
  rw [Finset.filter_union, hInitial, family_cell_readback C birth X hBornStart hCut hArrival k hk]
  ext u
  simp only [Finset.mem_union, mem_extrudedRegion]
  tauto

include C in
theorem initial_reserve_trueCharge_zero {P : Finset (Box 4)}
    (hP : TwoAxisCondition P) (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ))
    (hInitialCut : ∀ p, (initial p).cut ≤ start) (hInitialArrival : ∀ p, finish ≤ (initial p).arrival)
    (hApart : Pairwise fun p q => Disjoint (initial p).outgoing.footprint.finsetCells (initial q).outgoing.footprint.finsetCells) :
    finiteRegionCharge P ((Finset.univ.biUnion fun p => (initial p).cells).filter
      (fun u => start ≤ u movie ∧ u movie < finish)) = 0 := by
  have hWidth : start + (C.height : ℤ) = finish := by have hw := C.height_cast; omega
  have hRead := through_family_readback initial start C.height hInitialCut (fun p => by
    rw [hWidth]
    exact hInitialArrival p)
  rw [hWidth] at hRead
  rw [hRead, extrudedRegion_biUnion]
  have hPeriod : (M : ℕ) ∣ C.height :=
    Finset.dvd_sum (fun k hk => C.cell_width_dvd (Finset.mem_range.mp hk))
  have hd : ((Finset.univ : Finset κ) : Set κ).PairwiseDisjoint (fun p =>
      extrudedRegion movie start C.height (initial p).outgoing.footprint.finsetCells) := by
    intro p _ q _ hpq
    exact extrudedRegion_disjoint movie start C.height (hApart hpq)
  have hSum : finiteRegionCharge P (Finset.univ.biUnion fun p =>
      extrudedRegion movie start C.height (initial p).outgoing.footprint.finsetCells) =
      ∑ p : κ, finiteRegionCharge P (extrudedRegion movie start C.height (initial p).outgoing.footprint.finsetCells) := by
    unfold finiteRegionCharge
    exact Finset.sum_biUnion hd
  rw [hSum]
  exact Finset.sum_eq_zero (fun p _ => (initial p).outgoing.periodic_extrusion_charge_zero hP hM start C.height hPeriod)

end ContinuousRectangleTilings.OnlineParkedLedger
