import Theorems.RectangleTilingsNonspanningOrientedRunPackets
import Theorems.RectangleTilingsActualRunSourcePorts
import Theorems.RectangleTilingsLiteralMovieClipReadback
import Theorems.RectangleTilingsProtectedRunSource

set_option autoImplicit false
set_option maxHeartbeats 2500000
noncomputable section
namespace ContinuousRectangleTilings.NonspanningOrientedRunPacket

open ProjectedArray

variable {P : Finset (Box 4)} {A B : HalfOpenLatticeBox 4} {movie normal : Fin 4}
  {M : ℕ+} {bottom top expansion a K : ℕ} {band : EventInterval} {forward : Bool}
  {buffer gap guard sideBound groupBound : ℕ}
  (R : NonspanningOrientedRunPacket P A B movie normal M bottom top expansion a K band
    forward buffer gap guard sideBound groupBound)

theorem port_positive (ha : 0 < a) (p : Fin R.count) (j : Fin 4) :
    (R.port p).lower j < (R.port p).upper j := by
  by_cases hj : j = normal
  · subst j; exact (R.normal_positive_periodic p).1
  · exact sub_pos.mp ((Int.natCast_pos.mpr ha).trans_le (R.port_minimum p j hj))

theorem port_nested_reserve (ha : 0 < a) (p : Fin R.count) : (R.port p).IsNestedIn R.reserve := by
  have h := HalfOpenLatticeBox.endpoint_bounds_of_finset_subset (R.port_positive ha p)
    (R.toScheduledRunPortPacket.port_in_reserve p)
  exact fun j => ⟨(h j).1, (R.port_positive ha p j).le, (h j).2⟩

/-- All short source dimensions use the actual uniform export bound,
independently of the later scheduled wrapper width. -/
def sourcePorts (ha : 0 < a) (hn : normal ≠ movie)
    (hAllowed : if forward then B.upper movie ≠ A.upper movie else B.lower movie ≠ A.lower movie) :
    LiteralMoviePorts M movie (if forward then band.upper else band.lower)
      sideBound K forward R.toScheduledRunPortPacket.ports where
  count := R.count
  count_le := R.count_le
  box := R.port
  normal := fun _ => normal
  normal_ne := fun _ => hn
  normal_pos := fun p => (R.normal_positive_periodic p).1
  periodic := fun p => (R.normal_positive_periodic p).2
  transverse := fun p j hj => ⟨sub_pos.mpr (R.port_positive ha p j), R.side_bound p j hj⟩
  on_face := by
    intro p
    have h := R.facing p
    cases forward
    · change B.lower movie ≠ A.lower movie at hAllowed
      have hw := R.geometry.movie_window.1
      rw [directionalRunWindowLower, if_neg hAllowed] at hw
      exact h.trans hw
    · change B.upper movie ≠ A.upper movie at hAllowed
      have hw := R.geometry.movie_window.2
      rw [directionalRunWindowUpper, if_neg hAllowed] at hw
      exact h.trans hw
  disjoint := R.port_disjoint
  cover := rfl

def sourceClip (ha : 0 < a) (hn : normal ≠ movie)
    (hAllowed : if forward then B.upper movie ≠ A.upper movie else B.lower movie ≠ A.lower movie)
    (p : Fin R.count) : PeriodicMovieClip M movie :=
  (R.sourcePorts ha hn hAllowed).asPeriodicMovieClip p

/-- Reuse the checked protected batch, phase-margin, and support-group
export machinery without changing a count, source box, or reserve. -/
def toProtectedRunSource (ha : 0 < a) (hn : normal ≠ movie)
    (hAllowed : if forward then B.upper movie ≠ A.upper movie else B.lower movie ≠ A.lower movie) :
    ProtectedRunSource P A B movie normal M bottom top expansion a K buffer band forward where
  packet := R.toScheduledRunPortPacket
  normal_periodic := R.normal_positive_periodic
  on_face := (R.sourcePorts ha hn hAllowed).on_face
  far_port_end := R.normal_buffer
  boundary_ports := R.normal_ends

@[simp] theorem toProtectedRunSource_packet (ha : 0 < a) (hn : normal ≠ movie)
    (hAllowed : if forward then B.upper movie ≠ A.upper movie else B.lower movie ≠ A.lower movie) :
    (R.toProtectedRunSource ha hn hAllowed).packet = R.toScheduledRunPortPacket := rfl

variable (ha : 0 < a) (hn : normal ≠ movie)
  (hAllowed : if forward then B.upper movie ≠ A.upper movie else B.lower movie ≠ A.lower movie)

theorem sourceClip_cells (p : Fin R.count) :
    (R.sourceClip ha hn hAllowed p).movieCells = (R.port p).finsetCells :=
  (R.sourcePorts ha hn hAllowed).asPeriodicMovieClip_cells p

theorem sourceClip_axis (p : Fin R.count) : (R.sourceClip ha hn hAllowed p).axis = normal :=
  (R.sourcePorts ha hn hAllowed).clipNormal_eq p

theorem sourceClip_normal_buffer (p : Fin R.count) :
    let c := R.sourceClip ha hn hAllowed p
    (buffer : ℤ) ≤ c.footprint.lower c.normal - (projectedLatticeBox A movie).lower c.normal ∨
    (buffer : ℤ) ≤ (projectedLatticeBox A movie).upper c.normal - c.footprint.upper c.normal := by
  let T := R.sourcePorts ha hn hAllowed
  have he : movie.succAbove (T.clipNormal p) = normal := T.clipNormal_eq p
  change (buffer : ℤ) ≤ (R.port p).lower (movie.succAbove (T.clipNormal p)) - A.lower (movie.succAbove (T.clipNormal p)) ∨
    (buffer : ℤ) ≤ A.upper (movie.succAbove (T.clipNormal p)) - (R.port p).upper (movie.succAbove (T.clipNormal p))
  rw [he]
  exact R.normal_buffer p

theorem sourceClip_nonspanning (hb : 0 < buffer) (p : Fin R.count) :
    let c := R.sourceClip ha hn hAllowed p
    c.footprint.lower c.normal ≠ (projectedLatticeBox A movie).lower c.normal ∨
    c.footprint.upper c.normal ≠ (projectedLatticeBox A movie).upper c.normal := by
  have h := R.sourceClip_normal_buffer ha hn hAllowed p
  have hp : (0 : ℤ) < buffer := Int.natCast_pos.mpr hb
  dsimp only at h ⊢
  rcases h with h | h
  · exact Or.inl (by omega)
  · exact Or.inr (by omega)

end ContinuousRectangleTilings.NonspanningOrientedRunPacket
