import Theorems.RectangleTilingsScheduledStreamPhase
import Theorems.RectangleTilingsNativeForeignClearance
import Theorems.RectangleTilingsTerminalStreamCharge

/-! Tagged collector-source concatenation. Cross-source lane guards are
explicit, and neither source keys nor literal normal phases are discarded. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section

namespace ContinuousRectangleTilings

open scoped BigOperators Classical

structure CollectorSourceCatalogue (M : ℕ+) (movie : Fin 4) (ι : Type) [Fintype ι]
    (minimum upper terminalMin countBound : ℕ) (guard : ℤ) where
  clip : ι → PeriodicMovieClip M movie
  forward : ι → Bool
  face : ι → ℤ
  count_le : Fintype.card ι ≤ countBound
  normal_positive : ∀ p, 0 < (clip p).normalLength
  movie_width : ∀ p, terminalMin ≤ (clip p).width ∧ (clip p).width < terminalMin + (M : ℕ)
  transverse : ∀ p j, j ≠ (clip p).normal →
    (minimum : ℤ) ≤ (clip p).footprint.upper j - (clip p).footprint.lower j ∧
      (clip p).footprint.upper j - (clip p).footprint.lower j ≤ (upper : ℤ)
  on_face : ∀ p, (if forward p then (clip p).start + ((clip p).width : ℤ) else (clip p).start) = face p
  separated : Pairwise fun p q => (clip p).footprint.SeparatedBy (clip q).footprint guard

namespace CollectorSourceCatalogue

variable {M : ℕ+} {movie : Fin 4} {ι κ : Type} [Fintype ι] [Fintype κ]
    {minimum upper terminalMin countBound otherBound : ℕ} {guard : ℤ}

def region (A : CollectorSourceCatalogue M movie ι minimum upper terminalMin countBound guard) : Finset (Site 4) :=
  Finset.univ.biUnion fun p => (A.clip p).movieCells

def phaseKeys (A : CollectorSourceCatalogue M movie ι minimum upper terminalMin countBound guard)
    (r : CollectorPhaseGroup M) : Finset ι := Finset.univ.filter fun p => (A.clip p).phaseGroup = r

def phaseRegion (A : CollectorSourceCatalogue M movie ι minimum upper terminalMin countBound guard)
    (r : CollectorPhaseGroup M) : Finset (Site 4) :=
  (A.phaseKeys r).biUnion fun p => (A.clip p).movieCells

theorem phaseKeys_card_le
    (A : CollectorSourceCatalogue M movie ι minimum upper terminalMin countBound guard)
    (r : CollectorPhaseGroup M) : (A.phaseKeys r).card ≤ countBound :=
  (Finset.card_le_card (Finset.subset_univ _)).trans (by simpa only [Finset.card_univ] using A.count_le)

theorem phaseRegions_cover
    (A : CollectorSourceCatalogue M movie ι minimum upper terminalMin countBound guard) :
    Finset.univ.biUnion A.phaseRegion = A.region := by
  ext u
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, phaseRegion, phaseKeys,
    Finset.mem_filter, region]
  constructor
  · rintro ⟨r, p, ⟨_, _⟩, hp⟩
    exact ⟨p, hp⟩
  · rintro ⟨p, hp⟩
    exact ⟨(A.clip p).phaseGroup, p, rfl, hp⟩

theorem clips_pairwiseDisjoint
    (A : CollectorSourceCatalogue M movie ι minimum upper terminalMin countBound guard)
    (hGuard : 0 ≤ guard) : Pairwise fun p q => Disjoint (A.clip p).movieCells (A.clip q).movieCells := by
  intro p q hpq
  apply Finset.disjoint_left.mpr
  intro u hu hv
  exact Finset.disjoint_left.mp ((A.separated hpq).disjoint_finsetCells hGuard)
    ((mem_extrudedRegion _ _ _ _ _).mp hu).2.2 ((mem_extrudedRegion _ _ _ _ _).mp hv).2.2

def sum (A : CollectorSourceCatalogue M movie ι minimum upper terminalMin countBound guard)
    (B : CollectorSourceCatalogue M movie κ minimum upper terminalMin otherBound guard)
    (hCross : ∀ p q, (A.clip p).footprint.SeparatedBy (B.clip q).footprint guard) :
    CollectorSourceCatalogue M movie (ι ⊕ κ) minimum upper terminalMin (countBound + otherBound) guard where
  clip := Sum.elim A.clip B.clip
  forward := Sum.elim A.forward B.forward
  face := Sum.elim A.face B.face
  count_le := by
    rw [Fintype.card_sum]
    exact Nat.add_le_add A.count_le B.count_le
  normal_positive := by intro p; cases p with
    | inl p => exact A.normal_positive p
    | inr p => exact B.normal_positive p
  movie_width := by intro p; cases p with
    | inl p => exact A.movie_width p
    | inr p => exact B.movie_width p
  transverse := by intro p; cases p with
    | inl p => exact A.transverse p
    | inr p => exact B.transverse p
  on_face := by intro p; cases p with
    | inl p => exact A.on_face p
    | inr p => exact B.on_face p
  separated := by
    intro p q hpq
    cases p with
    | inl p => cases q with
      | inl q => exact A.separated (fun h => hpq (congrArg Sum.inl h))
      | inr q => exact hCross p q
    | inr p => cases q with
      | inl q => exact (hCross q p).symm
      | inr q => exact B.separated (fun h => hpq (congrArg Sum.inr h))

theorem sum_region
    (A : CollectorSourceCatalogue M movie ι minimum upper terminalMin countBound guard)
    (B : CollectorSourceCatalogue M movie κ minimum upper terminalMin otherBound guard)
    (hCross : ∀ p q, (A.clip p).footprint.SeparatedBy (B.clip q).footprint guard) :
    (A.sum B hCross).region = A.region ∪ B.region := by
  ext u
  simp only [region, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_union]
  constructor
  · rintro ⟨p | q, h⟩
    · exact Or.inl ⟨p, h⟩
    · exact Or.inr ⟨q, h⟩
  · rintro (⟨p, h⟩ | ⟨q, h⟩)
    · exact ⟨Sum.inl p, h⟩
    · exact ⟨Sum.inr q, h⟩

theorem sum_phaseKeys_card
    (A : CollectorSourceCatalogue M movie ι minimum upper terminalMin countBound guard)
    (B : CollectorSourceCatalogue M movie κ minimum upper terminalMin otherBound guard)
    (hCross : ∀ p q, (A.clip p).footprint.SeparatedBy (B.clip q).footprint guard)
    (r : CollectorPhaseGroup M) :
    ((A.sum B hCross).phaseKeys r).card ≤ countBound + otherBound :=
  (A.sum B hCross).phaseKeys_card_le r

theorem cross_regions_disjoint
    (A : CollectorSourceCatalogue M movie ι minimum upper terminalMin countBound guard)
    (B : CollectorSourceCatalogue M movie κ minimum upper terminalMin otherBound guard)
    (hCross : ∀ p q, (A.clip p).footprint.SeparatedBy (B.clip q).footprint guard)
    (hGuard : 0 ≤ guard) : Disjoint A.region B.region := by
  apply Finset.disjoint_left.mpr
  intro u hu hv
  obtain ⟨p, _, hu⟩ := Finset.mem_biUnion.mp hu
  obtain ⟨q, _, hv⟩ := Finset.mem_biUnion.mp hv
  exact Finset.disjoint_left.mp ((hCross p q).disjoint_finsetCells hGuard)
    ((mem_extrudedRegion _ _ _ _ _).mp hu).2.2 ((mem_extrudedRegion _ _ _ _ _).mp hv).2.2

theorem sum_charge {P : Finset (Box 4)}
    (A : CollectorSourceCatalogue M movie ι minimum upper terminalMin countBound guard)
    (B : CollectorSourceCatalogue M movie κ minimum upper terminalMin otherBound guard)
    (hCross : ∀ p q, (A.clip p).footprint.SeparatedBy (B.clip q).footprint guard)
    (hGuard : 0 ≤ guard) :
    finiteRegionCharge P (A.sum B hCross).region = finiteRegionCharge P A.region + finiteRegionCharge P B.region := by
  rw [sum_region]
  exact finiteRegionCharge_union _ _ _ (A.cross_regions_disjoint B hCross hGuard)

theorem phaseSlice_neutral {P : Finset (Box 4)} (hP : TwoAxisCondition P)
    (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ))
    (A : CollectorSourceCatalogue M movie ι minimum upper terminalMin countBound guard)
    (hGuard : 0 ≤ guard) (hCharge : finiteRegionCharge P A.region = 0)
    (r : CollectorPhaseGroup M) (level : ℤ) :
    let active := (A.phaseKeys r).filter fun p =>
      (A.clip p).normalStart ≤ level ∧ level < (A.clip p).normalStart + ((A.clip p).normalLength : ℤ)
    finiteRegionCharge (deleteAxisPalette P (movie.succAbove r.1))
      (active.biUnion fun p => (A.clip p).crossSection) = 0 := by
  exact PeriodicMovieClip.scheduledPhaseSlice_neutral hP hM Finset.univ A.clip
    (fun p _ q _ hpq => A.clips_pairwiseDisjoint hGuard hpq) hCharge r level

end CollectorSourceCatalogue

end ContinuousRectangleTilings
