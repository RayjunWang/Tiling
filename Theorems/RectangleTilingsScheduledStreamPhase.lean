import Theorems.RectangleTilingsCollectorPhaseChronology
import Theorems.RectangleTilingsRecodingGroupClips

/-! Assign exact absolute normal phases to the collector's scheduled slots. -/

set_option autoImplicit false
set_option maxHeartbeats 2100000
noncomputable section

namespace ContinuousRectangleTilings.PeriodicMovieClip

variable {M : ℕ+} {movie : Fin 4}

def phaseResidue (X : PeriodicMovieClip M movie) : Fin (M : ℕ) :=
  ⟨(X.normalStart % (M : ℤ)).toNat, by
    have hM : (0 : ℤ) < (M : ℤ) := by exact_mod_cast M.pos
    have hlo := Int.emod_nonneg X.normalStart hM.ne'
    have hhi := Int.emod_lt_of_pos X.normalStart hM
    exact Int.ofNat_lt.mp (by rw [Int.toNat_of_nonneg hlo]; exact hhi)⟩

def phaseGroup (X : PeriodicMovieClip M movie) : CollectorPhaseGroup M :=
  (X.normal, X.phaseResidue)

theorem phaseResidue_readback (X : PeriodicMovieClip M movie) :
    ((X.phaseResidue.val : ℕ) : ℤ) = X.normalStart % (M : ℤ) := by
  have hM : (0 : ℤ) < (M : ℤ) := by exact_mod_cast M.pos
  exact Int.toNat_of_nonneg (Int.emod_nonneg _ hM.ne')

theorem phaseGroup_eq_iff (X : PeriodicMovieClip M movie) (r : CollectorPhaseGroup M) :
    X.phaseGroup = r ↔ X.axis = movie.succAbove r.1 ∧ X.normalStart ≡ (r.2.val : ℤ) [ZMOD (M : ℤ)] := by
  have hrLo : (0 : ℤ) ≤ r.2.val := Int.natCast_nonneg _
  have hrHi : (r.2.val : ℤ) < (M : ℤ) := Int.ofNat_lt.mpr r.2.isLt
  have hMod : (r.2.val : ℤ) % (M : ℤ) = (r.2.val : ℤ) := Int.emod_eq_of_lt hrLo hrHi
  constructor
  · intro h
    have ha : X.normal = r.1 := congrArg Prod.fst h
    have hp : X.phaseResidue = r.2 := congrArg Prod.snd h
    refine ⟨congrArg movie.succAbove ha, ?_⟩
    change X.normalStart % (M : ℤ) = (r.2.val : ℤ) % (M : ℤ)
    rw [hMod, ← X.phaseResidue_readback, hp]
  · rintro ⟨ha, hp⟩
    apply Prod.ext
    · exact Fin.succAbove_right_injective ha
    · apply Fin.ext
      apply Int.ofNat_inj.mp
      change ((X.phaseResidue.val : ℕ) : ℤ) = (r.2.val : ℤ)
      rw [X.phaseResidue_readback]
      rw [← hMod]
      exact hp

/-- The exact group assigned to a movie slab has neutral projected
charge on every actual lattice slice of its retained normal intervals. -/
theorem scheduledPhaseSlice_neutral {P : Finset (Box 4)} {ι : Type*}
    (hP : TwoAxisCondition P) (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ))
    (I : Finset ι) (X : ι → PeriodicMovieClip M movie)
    (hDis : (I : Set ι).PairwiseDisjoint (fun p => (X p).movieCells))
    (hZero : finiteRegionCharge P (I.biUnion fun p => (X p).movieCells) = 0)
    (r : CollectorPhaseGroup M) (level : ℤ) :
    let group := I.filter (fun p => (X p).phaseGroup = r)
    let active := group.filter (fun p => (X p).normalStart ≤ level ∧ level < (X p).normalStart + ((X p).normalLength : ℤ))
    finiteRegionCharge (deleteAxisPalette P (movie.succAbove r.1))
      (active.biUnion fun p => (X p).crossSection) = 0 := by
  intro group active
  have hs := phaseSlice_neutral hP hM I X hDis hZero (movie.succAbove r.1) (r.2.val : ℤ) level
  simpa only [active, group, phaseGroup_eq_iff] using hs

end ContinuousRectangleTilings.PeriodicMovieClip
