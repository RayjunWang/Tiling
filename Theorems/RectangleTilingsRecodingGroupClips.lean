import Theorems.RectangleTilingsPeriodicMovieClip

/-! The two temporary ends of each recoding group on their actual normal supports. -/

set_option autoImplicit false
set_option maxHeartbeats 500000
noncomputable section

namespace ContinuousRectangleTilings.PeriodicMovieClip

variable {M : ℕ+} {movie : Fin 4}

def atFace (C : PeriodicMovieClip M movie) (start : ℤ) (width : ℕ) : PeriodicMovieClip M movie :=
  { C with start, width }

def translateFootprint (C : PeriodicMovieClip M movie) (shift : Site 3) : PeriodicMovieClip M movie where
  footprint := C.footprint.translate shift
  normal := C.normal
  start := C.start
  width := C.width
  ordered := fun j => add_le_add_right (C.ordered j) _
  periodic := by
    change (M : ℤ) ∣ shift C.normal + C.footprint.upper C.normal - (shift C.normal + C.footprint.lower C.normal)
    convert C.periodic using 1
    ring

theorem translateFootprint_normalStart (C : PeriodicMovieClip M movie) (shift : Site 3)
    (hShift : shift C.normal = 0) : (C.translateFootprint shift).normalStart = C.normalStart := by
  change shift C.normal + C.footprint.lower C.normal = C.footprint.lower C.normal
  rw [hShift, zero_add]

theorem translateFootprint_normalLength (C : PeriodicMovieClip M movie) (shift : Site 3) :
    (C.translateFootprint shift).normalLength = C.normalLength := by
  change (shift C.normal + C.footprint.upper C.normal - (shift C.normal + C.footprint.lower C.normal)).toNat =
    (C.footprint.upper C.normal - C.footprint.lower C.normal).toNat
  congr 1
  ring

def recodingClips {ι : Type*} (S : ι → PeriodicMovieClip M movie) (δ : ι → Site 3)
    (start : ℤ) (H : ℕ) (before after : ι → ℕ) : ι ⊕ ι → PeriodicMovieClip M movie
  | Sum.inl p => (S p).atFace start (before p)
  | Sum.inr p => ((S p).translateFootprint (δ p)).atFace
      (start + (H : ℤ) - (after p : ℤ)) (after p)

def movieCells (C : PeriodicMovieClip M movie) : Finset (Site 4) :=
  extrudedRegion movie C.start C.width C.footprint.finsetCells

/-- Both ends of each pair land in the same normal phase group as the
original stream, with precisely its original normal interval. -/
theorem recodingClips_normalSupport {ι : Type*} (S : ι → PeriodicMovieClip M movie) (δ : ι → Site 3)
    (start : ℤ) (H : ℕ) (before after : ι → ℕ)
    (p : ι) (hKeep : δ p (S p).normal = 0) :
    let T := recodingClips S δ start H before after
    (T (.inl p)).axis = (S p).axis ∧ (T (.inr p)).axis = (S p).axis ∧
    (T (.inl p)).normalStart = (S p).normalStart ∧ (T (.inr p)).normalStart = (S p).normalStart ∧
    (T (.inl p)).normalLength = (S p).normalLength ∧ (T (.inr p)).normalLength = (S p).normalLength :=
  ⟨rfl, rfl, rfl, (S p).translateFootprint_normalStart (δ p) hKeep,
    rfl, (S p).translateFootprint_normalLength (δ p)⟩

/-- Literal pair data used by the positive phase processor. Every slice
of the selected normal phase is neutral in the projected palette. -/
theorem recodingClips_neutral {P : Finset (Box 4)} {ι : Type*}
    (hP : TwoAxisCondition P) (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ))
    (I : Finset ι) (S : ι → PeriodicMovieClip M movie) (δ : ι → Site 3)
    (start : ℤ) (H : ℕ) (before after : ι → ℕ) (hH : (M : ℕ) ∣ H)
    (hShift : ∀ p ∈ I, ∀ j, (M : ℤ) ∣ δ p j)
    (hKeep : ∀ p ∈ I, δ p (S p).normal = 0)
    (hSum : ∀ p ∈ I, (M : ℕ) ∣ before p + after p)
    (hEnds : ∀ p ∈ I, ∀ q ∈ I, before p + after q ≤ H)
    (hIn : (I : Set ι).PairwiseDisjoint fun p => (S p).footprint.finsetCells)
    (hOut : (I : Set ι).PairwiseDisjoint fun p => ((S p).footprint.translate (δ p)).finsetCells) :
    let T := recodingClips S δ start H before after
    let J := I.disjSum I
    ((J : Set (ι ⊕ ι)).PairwiseDisjoint fun p => (T p).movieCells) ∧
      finiteRegionCharge P (J.biUnion fun p => (T p).movieCells) = 0 := by
  classical
  intro T J
  let F (p : ι) := (S p).footprint
  let normal (p : ι) := (S p).axis
  have hNorm (p : ι) (hp : p ∈ I) (j : Fin 3) (h : movie.succAbove j = normal p) :
      (M : ℤ) ∣ (F p).upper j - (F p).lower j := by
    have he : j = (S p).normal := Fin.succAbove_right_injective h
    simpa only [he] using (S p).periodic
  have hK (p : ι) (hp : p ∈ I) (j : Fin 3) (h : movie.succAbove j = normal p) : δ p j = 0 := by
    have he : j = (S p).normal := Fin.succAbove_right_injective h
    subst j
    exact hKeep p hp
  let input (p : ι) := (T (.inl p)).movieCells
  let output (p : ι) := (T (.inr p)).movieCells
  obtain ⟨hI, hO, hBoth, hZero⟩ : ((I : Set ι).PairwiseDisjoint input) ∧
      ((I : Set ι).PairwiseDisjoint output) ∧ Disjoint (I.biUnion input) (I.biUnion output) ∧
        finiteRegionCharge P (I.biUnion input ∪ I.biUnion output) = 0 :=
    hP.recodingFacePairFamily_four M hM movie I normal F δ start H before after hH
      (fun p _ => Fin.succAbove_ne movie (S p).normal) (fun p _ => (S p).ordered)
      hNorm hShift hK hSum hEnds hIn hOut
  have hApart : (J : Set (ι ⊕ ι)).PairwiseDisjoint (fun p => (T p).movieCells) := by
    intro p hp q hq hpq
    cases p with
    | inl p =>
      have hp' := Finset.inl_mem_disjSum.mp hp
      cases q with
      | inl q =>
        exact hI hp' (Finset.inl_mem_disjSum.mp hq) (fun he => hpq (congrArg Sum.inl he))
      | inr q =>
        exact hBoth.mono (Finset.subset_biUnion_of_mem input hp')
          (Finset.subset_biUnion_of_mem output (Finset.inr_mem_disjSum.mp hq))
    | inr p =>
      have hp' := Finset.inr_mem_disjSum.mp hp
      cases q with
      | inl q =>
        exact hBoth.symm.mono (Finset.subset_biUnion_of_mem output hp')
          (Finset.subset_biUnion_of_mem input (Finset.inl_mem_disjSum.mp hq))
      | inr q =>
        exact hO hp' (Finset.inr_mem_disjSum.mp hq) (fun he => hpq (congrArg Sum.inr he))
  have hUnion : (J.biUnion fun p => (T p).movieCells) = I.biUnion input ∪ I.biUnion output := by
    ext u
    simp only [J, Finset.mem_union, Finset.mem_biUnion, Finset.mem_disjSum]
    constructor
    · rintro ⟨p, (⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩), hu⟩
      · exact Or.inl ⟨x, hx, hu⟩
      · exact Or.inr ⟨x, hx, hu⟩
    · rintro (⟨p, hp, hu⟩ | ⟨p, hp, hu⟩)
      · exact ⟨Sum.inl p, Or.inl ⟨p, hp, rfl⟩, hu⟩
      · exact ⟨Sum.inr p, Or.inr ⟨p, hp, rfl⟩, hu⟩
  have hNeutral : finiteRegionCharge P (J.biUnion fun p => (T p).movieCells) = 0 := hUnion.symm ▸ hZero
  exact ⟨hApart, hNeutral⟩

end ContinuousRectangleTilings.PeriodicMovieClip
