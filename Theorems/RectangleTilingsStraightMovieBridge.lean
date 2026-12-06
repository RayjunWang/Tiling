import Theorems.RectangleTilingsStreamLaneStates
import Theorems.RectangleTilingsLiteralMovieClipReadback
import Theorems.RectangleTilingsReflectedOuterCap

/-! One actual continuously reserved stream span between two exposed ports. -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section

namespace ContinuousRectangleTilings

structure StraightMovieBridge (M : ℕ+) (movie : Fin 4) where
  outgoing : PeriodicMovieClip M movie
  arrival : ℤ
  arrivalWidth : ℕ
  ordered : outgoing.start + (outgoing.width : ℤ) ≤ arrival
  phase : outgoing.start + (outgoing.width : ℤ) ≡ arrival [ZMOD (M : ℤ)]
  widths : (M : ℕ) ∣ outgoing.width + arrivalWidth

namespace StraightMovieBridge

variable {M : ℕ+} {movie : Fin 4}

def cut (X : StraightMovieBridge M movie) : ℤ := X.outgoing.start + (X.outgoing.width : ℤ)

def gap (X : StraightMovieBridge M movie) : ℕ := (X.arrival - X.cut).toNat

def incoming (X : StraightMovieBridge M movie) : PeriodicMovieClip M movie :=
  X.outgoing.atFace X.arrival X.arrivalWidth

def middle (X : StraightMovieBridge M movie) : Finset (Site 4) :=
  extrudedRegion movie X.cut X.gap X.outgoing.footprint.finsetCells

def cells (X : StraightMovieBridge M movie) : Finset (Site 4) :=
  (X.outgoing.movieCells ∪ X.middle) ∪ X.incoming.movieCells

theorem gap_cast (X : StraightMovieBridge M movie) : (X.gap : ℤ) = X.arrival - X.cut :=
  Int.toNat_of_nonneg (sub_nonneg.mpr X.ordered)

theorem gap_dvd (X : StraightMovieBridge M movie) : (M : ℕ) ∣ X.gap := by
  apply Int.natCast_dvd_natCast.mp
  rw [X.gap_cast]
  exact Int.modEq_iff_dvd.mp X.phase

theorem exactCells (X : StraightMovieBridge M movie) :
    X.cells = extrudedRegion movie X.outgoing.start
      ((X.outgoing.width + X.gap) + X.arrivalWidth) X.outgoing.footprint.finsetCells := by
  have h1 := (extrudedRegion_append movie X.outgoing.footprint.finsetCells X.outgoing.start
    X.outgoing.width X.gap).2
  have h2 := (extrudedRegion_append movie X.outgoing.footprint.finsetCells X.outgoing.start
    (X.outgoing.width + X.gap) X.arrivalWidth).2
  have hCut : X.outgoing.start + ((X.outgoing.width + X.gap : ℕ) : ℤ) = X.arrival := by
    rw [Nat.cast_add, X.gap_cast, ← add_assoc]
    change X.cut + (X.arrival - X.cut) = X.arrival
    ring
  rw [hCut, ← h1] at h2
  exact h2

theorem exists_uniform_positive {P : Finset (Box 4)} (hP : TwoAxisCondition P) (movie : Fin 4) :
    ∃ minimum : ℕ, 0 < minimum ∧
      ∀ (M : ℕ+) (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)) (X : StraightMovieBridge M movie),
      (∀ j ≠ X.outgoing.normal, (minimum : ℤ) ≤ X.outgoing.footprint.upper j - X.outgoing.footprint.lower j) →
        FiniteRegionTiling P X.cells := by
  let localFill (j : Fin 3) := hP.exists_streamClipBridge_four movie (movie.succAbove j) (Fin.succAbove_ne _ _)
  let minimum : ℕ := (Finset.univ.sup fun j => (localFill j).choose) + 1
  refine ⟨minimum, Nat.succ_pos _, ?_⟩
  intro M hM X hWide
  let normal := X.outgoing.normal
  have hBound : ((localFill normal).choose : ℤ) ≤ (minimum : ℤ) :=
    Int.ofNat_le.mpr ((Finset.le_sup (f := fun j => (localFill j).choose)
      (Finset.mem_univ normal)).trans (Nat.le_succ _))
  have hWide' (j : Fin 3) (hj : movie.succAbove j ≠ movie.succAbove normal) :
      ((localFill normal).choose : ℤ) ≤ X.outgoing.footprint.upper j - X.outgoing.footprint.lower j :=
    hBound.trans (hWide j (fun h => hj (congrArg movie.succAbove h)))
  have hPer (j : Fin 3) (hj : movie.succAbove j = movie.succAbove normal) :
      (M : ℤ) ∣ X.outgoing.footprint.upper j - X.outgoing.footprint.lower j := by
    have he : j = X.outgoing.normal := Fin.succAbove_right_injective hj
    simpa only [he] using X.outgoing.periodic
  have h := (localFill normal).choose_spec.2 M hM X.outgoing.footprint X.outgoing.ordered
    hWide' hPer X.cut X.outgoing.width X.gap X.arrivalWidth X.gap_dvd X.widths
  have hStart : X.cut - (X.outgoing.width : ℤ) = X.outgoing.start := by unfold cut; ring
  have hArrive : X.cut + (X.gap : ℤ) = X.arrival := by rw [X.gap_cast]; ring
  have hTile := h.2.2
  rw [hStart, hArrive] at hTile
  exact hTile

/-- A stream bridge is confined to the indicated literal base lane. -/
theorem disjoint_of_lane_disjoint (A B : StraightMovieBridge M movie)
    (hApart : Disjoint A.outgoing.footprint.finsetCells B.outgoing.footprint.finsetCells) :
    Disjoint A.cells B.cells := by
  rw [A.exactCells, B.exactCells]
  apply Finset.disjoint_left.mpr
  intro u ha hb
  exact Finset.disjoint_left.mp hApart ((mem_extrudedRegion _ _ _ _ _).mp ha).2.2
    ((mem_extrudedRegion _ _ _ _ _).mp hb).2.2


/-- Reverse the stream toward an earlier movie face while preserving
both literal end windows and the entire positive middle. -/
def reflect (X : StraightMovieBridge M movie) (center : ℤ) : StraightMovieBridge M movie where
  outgoing := X.outgoing.atFace (center - (X.arrival + (X.arrivalWidth : ℤ))) X.arrivalWidth
  arrival := center - X.cut
  arrivalWidth := X.outgoing.width
  ordered := by
    change center - (X.arrival + (X.arrivalWidth : ℤ)) + (X.arrivalWidth : ℤ) ≤ center - X.cut
    have h := X.ordered
    change X.cut ≤ X.arrival at h
    omega
  phase := by
    change center - (X.arrival + (X.arrivalWidth : ℤ)) + (X.arrivalWidth : ℤ) ≡ center - X.cut [ZMOD (M : ℤ)]
    rw [show center - (X.arrival + (X.arrivalWidth : ℤ)) + (X.arrivalWidth : ℤ) = center - X.arrival by ring]
    exact (Int.ModEq.refl center).sub X.phase.symm
  widths := by
    change (M : ℕ) ∣ X.arrivalWidth + X.outgoing.width
    rw [add_comm]
    exact X.widths

theorem reflect_gap (X : StraightMovieBridge M movie) (center : ℤ) :
    (X.reflect center).gap = X.gap := by
  apply Int.ofNat_inj.mp
  rw [StraightMovieBridge.gap_cast, X.gap_cast]
  change center - X.cut - (center - (X.arrival + (X.arrivalWidth : ℤ)) + (X.arrivalWidth : ℤ)) =
    X.arrival - X.cut
  ring

theorem reflect_cells (X : StraightMovieBridge M movie) (center : ℤ) :
    (X.reflect center).cells = reflectRegion movie center X.cells := by
  rw [StraightMovieBridge.exactCells, X.exactCells, reflectRegion_movie_extruded, X.reflect_gap]
  have hWidth : X.arrivalWidth + X.gap + X.outgoing.width = X.outgoing.width + X.gap + X.arrivalWidth := by omega
  change extrudedRegion movie (center - (X.arrival + (X.arrivalWidth : ℤ)))
    (X.arrivalWidth + X.gap + X.outgoing.width) X.outgoing.footprint.finsetCells =
    extrudedRegion movie (center - (X.outgoing.start + ((X.outgoing.width + X.gap + X.arrivalWidth : ℕ) : ℤ)))
      (X.outgoing.width + X.gap + X.arrivalWidth) X.outgoing.footprint.finsetCells
  rw [hWidth]
  congr 1
  have h := X.gap_cast
  change (X.gap : ℤ) = X.arrival - (X.outgoing.start + (X.outgoing.width : ℤ)) at h
  push_cast
  omega

end StraightMovieBridge
end ContinuousRectangleTilings
