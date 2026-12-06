import Theorems.RectangleTilingsPhaseReadyRawContinuingFamily
import Theorems.RectangleTilingsActualCollectorSlotJoin

/-! The actual continuing collector lanes, indexed by their original
left/right source keys. No packet heights or normal endpoints are
replaced when the raw finite family is passed to periodic padding. -/

set_option autoImplicit false
set_option maxHeartbeats 2900000
noncomputable section

namespace ContinuousRectangleTilings.StraightMovieBridge

open scoped Classical

variable {M : ℕ+} {movie : Fin 4} {ι κ : Type}

def continuingLaneIndex (J : Finset ι) (receive : ι → ℕ)
    (K : Finset κ) (emit : κ → ℕ) (k : ℕ) : Finset (ι ⊕ κ) :=
  (J.filter fun p => k < receive p).disjSum (K.filter fun q => emit q < k)

def continuingLaneClip (X : ι → StraightMovieBridge M movie)
    (Y : κ → StraightMovieBridge M movie) : ι ⊕ κ → PeriodicMovieClip M movie :=
  Sum.elim (fun p => (X p).outgoing) (fun q => (Y q).outgoing)

theorem continuingLaneIndex_subset (J : Finset ι) (receive : ι → ℕ)
    (K : Finset κ) (emit : κ → ℕ) (k : ℕ) :
    continuingLaneIndex J receive K emit k ⊆ J.disjSum K := by
  rintro (p | q) hp
  · exact Finset.inl_mem_disjSum.mpr (Finset.mem_filter.mp (Finset.inl_mem_disjSum.mp hp)).1
  · exact Finset.inr_mem_disjSum.mpr (Finset.mem_filter.mp (Finset.inr_mem_disjSum.mp hp)).1

theorem continuingLaneIndex_card_le (J : Finset ι) (receive : ι → ℕ)
    (K : Finset κ) (emit : κ → ℕ) (k : ℕ) :
    (continuingLaneIndex J receive K emit k).card ≤ J.card + K.card := by
  have h := Finset.card_le_card (continuingLaneIndex_subset J receive K emit k)
  simpa only [Finset.card_disjSum] using h

theorem continuingLaneCatalogue_raw_readback (J : Finset ι) (X : ι → StraightMovieBridge M movie)
    (receive : ι → ℕ) (K : Finset κ) (Y : κ → StraightMovieBridge M movie) (emit : κ → ℕ) (k : ℕ) :
    ((continuingLaneIndex J receive K emit k).biUnion fun p =>
      (continuingLaneClip X Y p).footprint.finsetCells) = continuingCollectorLanes J X receive K Y emit k := by
  classical
  ext u
  simp only [continuingLaneIndex, continuingLaneClip, continuingCollectorLanes,
    Finset.mem_biUnion, Finset.mem_disjSum, Finset.mem_union]
  constructor
  · rintro ⟨p, (⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩), hu⟩
    · exact Or.inl ⟨q, hq, hu⟩
    · exact Or.inr ⟨q, hq, hu⟩
  · rintro (⟨p, hp, hu⟩ | ⟨q, hq, hu⟩)
    · exact ⟨Sum.inl p, Or.inl ⟨p, hp, rfl⟩, hu⟩
    · exact ⟨Sum.inr q, Or.inr ⟨q, hq, rfl⟩, hu⟩

theorem continuingLaneCatalogue_normal_period
    (X : ι → StraightMovieBridge M movie) (Y : κ → StraightMovieBridge M movie) (p : ι ⊕ κ) :
    (M : ℤ) ∣ (continuingLaneClip X Y p).footprint.upper (continuingLaneClip X Y p).normal -
      (continuingLaneClip X Y p).footprint.lower (continuingLaneClip X Y p).normal :=
  (continuingLaneClip X Y p).periodic

theorem continuingLaneCatalogue_pair_guard
    (J : Finset ι) (X : ι → StraightMovieBridge M movie) (receive : ι → ℕ)
    (K : Finset κ) (Y : κ → StraightMovieBridge M movie) (emit : κ → ℕ) (k : ℕ) (guard : ℤ)
    (hJ : (J : Set ι).Pairwise fun p q => (X p).outgoing.footprint.SeparatedBy (X q).outgoing.footprint guard)
    (hK : (K : Set κ).Pairwise fun p q => (Y p).outgoing.footprint.SeparatedBy (Y q).outgoing.footprint guard)
    (hCross : ∀ p ∈ J, ∀ q ∈ K, (X p).outgoing.footprint.SeparatedBy (Y q).outgoing.footprint guard) :
    ((continuingLaneIndex J receive K emit k : Finset (ι ⊕ κ)) : Set (ι ⊕ κ)).Pairwise fun p q =>
      (continuingLaneClip X Y p).footprint.SeparatedBy (continuingLaneClip X Y q).footprint guard := by
  rintro (p | p) hp (q | q) hq hne
  · exact hJ (Finset.mem_filter.mp (Finset.inl_mem_disjSum.mp hp)).1
      (Finset.mem_filter.mp (Finset.inl_mem_disjSum.mp hq)).1 (fun h => hne (congrArg Sum.inl h))
  · exact hCross p (Finset.mem_filter.mp (Finset.inl_mem_disjSum.mp hp)).1
      q (Finset.mem_filter.mp (Finset.inr_mem_disjSum.mp hq)).1
  · obtain ⟨j, hj⟩ := hCross q (Finset.mem_filter.mp (Finset.inl_mem_disjSum.mp hq)).1
      p (Finset.mem_filter.mp (Finset.inr_mem_disjSum.mp hp)).1
    exact ⟨j, hj.symm⟩
  · exact hK (Finset.mem_filter.mp (Finset.inr_mem_disjSum.mp hp)).1
      (Finset.mem_filter.mp (Finset.inr_mem_disjSum.mp hq)).1 (fun h => hne (congrArg Sum.inr h))

theorem continuingLaneCatalogue_projected_neutral {P : Finset (Box 4)}
    (hP : TwoAxisCondition P) (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ))
    (J : Finset ι) (X : ι → StraightMovieBridge M movie) (receive : ι → ℕ)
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
      (base \ (physical ∪ (continuingLaneIndex J receive K emit k).biUnion
        (fun p => (continuingLaneClip X Y p).footprint.finsetCells))) = 0 := by
  rw [continuingLaneCatalogue_raw_readback]
  exact continuingCollectorLanes_projected_neutral hP hM J X receive K Y emit base physical
    hRaw hJ hK hSepJ hSepK hCross k

end ContinuousRectangleTilings.StraightMovieBridge
