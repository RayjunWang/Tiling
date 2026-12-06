import Theorems.RectangleTilingsPhaseProjectedBoxGeometry
import Theorems.RectangleTilingsLiteralMovieClipReadback

/-! A gap between two exact source ports at the same movie face is a
genuine projected gap. A positive periodic support is at least one period. -/

set_option autoImplicit false
set_option maxHeartbeats 3000000
noncomputable section

namespace ContinuousRectangleTilings.ProjectedArray.LiteralMoviePorts

variable {M : ℕ+} {movie : Fin 4} {face : ℤ} {upper bound : ℕ} {forward : Bool}
  {U : Finset (Site 4)}

theorem footprint_separated_of_port_gap
    (S : LiteralMoviePorts M movie face upper bound forward U) {p q : Fin S.count} {gap : ℤ}
    (hGap : 0 ≤ gap) (h : (S.box p).SeparatedBy (S.box q) gap) :
    (S.footprint p).SeparatedBy (S.footprint q) gap := by
  have hPos (r : Fin S.count) : (S.box r).lower movie < (S.box r).upper movie :=
    sub_pos.mp (S.transverse r movie (S.normal_ne r).symm).1
  cases forward
  · have hActive (r : Fin S.count) : (S.box r).lower movie ≤ face ∧ face < (S.box r).upper movie := by
      have he : (S.box r).lower movie = face := S.on_face r
      have hr := hPos r
      exact ⟨he.le, by omega⟩
    exact h.projected_of_common_normal hGap face (hActive p) (hActive q)
  · have hActive (r : Fin S.count) :
        (S.box r).lower movie ≤ face - 1 ∧ face - 1 < (S.box r).upper movie := by
      have he : (S.box r).upper movie = face := S.on_face r
      have hp := hPos r
      omega
    exact h.projected_of_common_normal hGap (face - 1) (hActive p) (hActive q)

theorem one_period_le_normalLength
    (S : LiteralMoviePorts M movie face upper bound forward U) (p : Fin S.count) :
    (M : ℕ) ≤ (S.asPeriodicMovieClip p).normalLength := by
  let C := S.asPeriodicMovieClip p
  have hPos : 0 < (C.normalLength : ℤ) := by
    rw [C.normalLength_cast]
    change (0 : ℤ) < (S.box p).upper (movie.succAbove (S.clipNormal p)) -
      (S.box p).lower (movie.succAbove (S.clipNormal p))
    rw [S.clipNormal_eq]
    exact sub_pos.mpr (S.normal_pos p)
  exact Nat.le_of_dvd (Int.natCast_pos.mp hPos) C.normalLength_dvd

end ContinuousRectangleTilings.ProjectedArray.LiteralMoviePorts

