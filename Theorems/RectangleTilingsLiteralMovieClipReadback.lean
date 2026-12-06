import Theorems.RectangleTilingsRecodingGroupClips
import Theorems.RectangleTilingsLiteralMoviePorts

/-! The normal and movie descriptions of literal outgoing ports coincide. -/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings.ProjectedArray.LiteralMoviePorts

variable {M : ℕ+} {movie : Fin 4} {face : ℤ}
variable {upper bound : ℕ} {forward : Bool} {U : Finset (Site 4)}

def movieWidth (S : LiteralMoviePorts M movie face upper bound forward U) (p : Fin S.count) : ℕ :=
  ((S.box p).upper movie - (S.box p).lower movie).toNat

theorem movieWidth_cast (S : LiteralMoviePorts M movie face upper bound forward U) (p : Fin S.count) :
    (S.movieWidth p : ℤ) = (S.box p).upper movie - (S.box p).lower movie :=
  Int.toNat_of_nonneg (S.transverse p movie (S.normal_ne p).symm).1.le

theorem movieWidth_pos_le (S : LiteralMoviePorts M movie face upper bound forward U) (p : Fin S.count) :
    0 < S.movieWidth p ∧ S.movieWidth p ≤ upper := by
  obtain ⟨hPos, hLe⟩ := S.transverse p movie (S.normal_ne p).symm
  rw [← S.movieWidth_cast p] at hPos hLe
  exact ⟨by exact_mod_cast hPos, Int.ofNat_le.mp hLe⟩

def clipNormal (S : LiteralMoviePorts M movie face upper bound forward U) (p : Fin S.count) : Fin 3 :=
  (Fin.exists_succAbove_eq (S.normal_ne p)).choose

theorem clipNormal_eq (S : LiteralMoviePorts M movie face upper bound forward U) (p : Fin S.count) :
    movie.succAbove (S.clipNormal p) = S.normal p :=
  (Fin.exists_succAbove_eq (S.normal_ne p)).choose_spec

def asPeriodicMovieClip (S : LiteralMoviePorts M movie face upper bound forward U) (p : Fin S.count) :
    PeriodicMovieClip M movie where
  footprint := S.footprint p
  normal := S.clipNormal p
  ordered := by
    intro j
    change (S.box p).lower (movie.succAbove j) ≤ (S.box p).upper (movie.succAbove j)
    by_cases h : movie.succAbove j = S.normal p
    · rw [h]
      exact (S.normal_pos p).le
    · exact sub_nonneg.mp (S.transverse p _ h).1.le
  periodic := by
    change (M : ℤ) ∣ (S.box p).upper (movie.succAbove (S.clipNormal p)) -
      (S.box p).lower (movie.succAbove (S.clipNormal p))
    rw [S.clipNormal_eq p]
    exact S.periodic p
  start := (S.box p).lower movie
  width := S.movieWidth p

theorem asPeriodicMovieClip_box (S : LiteralMoviePorts M movie face upper bound forward U) (p : Fin S.count) :
    (S.asPeriodicMovieClip p).box = S.box p := by
  apply extrudedBox_projected_eq_of_normal_endpoints
  · rfl
  · change (S.box p).upper movie = (S.box p).lower movie + (S.movieWidth p : ℤ)
    rw [S.movieWidth_cast]
    ring

theorem asPeriodicMovieClip_cells (S : LiteralMoviePorts M movie face upper bound forward U) (p : Fin S.count) :
    (S.asPeriodicMovieClip p).movieCells = (S.box p).finsetCells := by
  rw [PeriodicMovieClip.movieCells, extrudedRegion_box]
  exact congrArg HalfOpenLatticeBox.finsetCells (S.asPeriodicMovieClip_box p)

theorem asPeriodicMovieClip_endpoints (S : LiteralMoviePorts M movie face upper bound forward U) (p : Fin S.count) :
    (S.asPeriodicMovieClip p).start = if forward then face - (S.movieWidth p : ℤ) else face := by
  have h := S.on_face p
  cases forward
  · exact h
  · simp only [if_true] at h ⊢
    change (S.box p).lower movie = face - (S.movieWidth p : ℤ)
    rw [S.movieWidth_cast p]
    omega

theorem asPeriodicMovieClip_cover (S : LiteralMoviePorts M movie face upper bound forward U) :
    (Finset.univ : Finset (Fin S.count)).biUnion (fun p => (S.asPeriodicMovieClip p).movieCells) = U := by
  simpa only [S.asPeriodicMovieClip_cells] using S.cover

end ContinuousRectangleTilings.ProjectedArray.LiteralMoviePorts
