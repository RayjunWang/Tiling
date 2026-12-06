import Theorems.RectangleTilingsScheduledMovieRealization
import Theorems.RectangleTilingsLiteralMoviePortsUnion
import Theorems.RectangleTilingsFatFaceClearance

/-! Read actual split or unsplit outlets as one literal source interface. -/

set_option autoImplicit false
set_option maxHeartbeats 2400000
noncomputable section

namespace ContinuousRectangleTilings

open ProjectedArray

namespace ScheduledRunPortPacket

variable {P : Finset (Box 4)} {A B : HalfOpenLatticeBox 4} {movie normal : Fin 4}
    {M : ℕ+} {bottom top expansion a K : ℕ} {band : EventInterval}

theorem port_in_reserve (R : ScheduledRunPortPacket P A B movie normal M bottom top expansion a K band)
    (p : Fin R.count) : (R.port p).finsetCells ⊆ R.reserve.finsetCells := by
  intro u hu
  exact R.footprint (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨p, Finset.mem_univ _, hu⟩))

theorem width_le (R : ScheduledRunPortPacket P A B movie normal M bottom top expansion a K band)
    (ha : 0 < a) (p : Fin R.count) (hNormal : (R.port p).lower normal < (R.port p).upper normal)
    (j : Fin 4) (hj : j ≠ normal) :
    (R.port p).upper j - (R.port p).lower j ≤ ((max expansion (band.width + bottom + top) : ℕ) : ℤ) := by
  have hPos (k : Fin 4) : (R.port p).lower k < (R.port p).upper k := by
    by_cases hk : k = normal
    · subst k
      exact hNormal
    · exact sub_pos.mp ((Int.natCast_pos.mpr ha).trans_le (R.port_minimum p k hk))
  obtain ⟨hl, hu⟩ := HalfOpenLatticeBox.endpoint_bounds_of_finset_subset hPos (R.port_in_reserve p) j
  by_cases hm : j = movie
  · subst j
    have hw := runBand_width A movie bottom top band
    have hb := R.geometry.in_band
    have hb' : ((band.width + bottom + top : ℕ) : ℤ) ≤ ((max expansion (band.width + bottom + top) : ℕ) : ℤ) :=
      Int.ofNat_le.mpr (le_max_right _ _)
    omega
  · have hw := R.geometry.transverse_width j hm hj
    have he : (expansion : ℤ) ≤ ((max expansion (band.width + bottom + top) : ℕ) : ℤ) :=
      Int.ofNat_le.mpr (le_max_left _ _)
    omega

def toLiteralPorts (R : ScheduledRunPortPacket P A B movie normal M bottom top expansion a K band)
    (ha : 0 < a) (hn : normal ≠ movie) (width : ℕ) (hWidth : max expansion (band.width + bottom + top) ≤ width)
    (forward : Bool) (face : ℤ)
    (hNormal : ∀ p, (R.port p).lower normal < (R.port p).upper normal ∧
      (M : ℤ) ∣ (R.port p).upper normal - (R.port p).lower normal)
    (hFace : ∀ p, (if forward then (R.port p).upper movie else (R.port p).lower movie) = face) :
    LiteralMoviePorts M movie face width K forward R.ports where
  count := R.count
  count_le := R.count_le
  box := R.port
  normal := fun _ => normal
  normal_ne := fun _ => hn
  normal_pos := fun p => (hNormal p).1
  periodic := fun p => (hNormal p).2
  transverse := fun p j hj => ⟨(Int.natCast_pos.mpr ha).trans_le (R.port_minimum p j hj),
    (R.width_le ha p (hNormal p).1 j hj).trans (Int.ofNat_le.mpr hWidth)⟩
  on_face := hFace
  disjoint := R.port_disjoint
  cover := rfl

end ScheduledRunPortPacket

namespace OrientedScheduledRunPacket

theorem toRunPortPacket_sourceReadback
    {P : Finset (Box 4)} {A B : HalfOpenLatticeBox 4} {movie normal : Fin 4}
    {M : ℕ+} {bottom top expansion a K : ℕ} {band : EventInterval} {forward : Bool}
    (R : OrientedScheduledRunPacket P A B movie normal M bottom top expansion a K band forward)
    (hn : normal ≠ movie) (hPositive : B.lower normal < B.upper normal) :
    (∀ p, (R.toRunPortPacket.port p).lower normal < (R.toRunPortPacket.port p).upper normal ∧
      (M : ℤ) ∣ (R.toRunPortPacket.port p).upper normal - (R.toRunPortPacket.port p).lower normal) ∧
    (∀ p, (if forward then (R.toRunPortPacket.port p).upper movie else (R.toRunPortPacket.port p).lower movie) =
      (if forward then directionalRunWindowUpper A B movie band else directionalRunWindowLower A B movie band)) := by
  refine ⟨?_, ?_⟩
  · intro p
    change (R.port p).lower normal < (R.port p).upper normal ∧
      (M : ℤ) ∣ (R.port p).upper normal - (R.port p).lower normal
    rw [(R.port_geometry p).1, (R.port_geometry p).2.1]
    have h := R.periodic_base normal hn
    rw [R.geometry.normal_exact.1, R.geometry.normal_exact.2] at h
    exact ⟨hPositive, h⟩
  · intro p
    have h := (R.port_geometry p).2.2.1
    cases forward
    · exact h.trans R.geometry.movie_window.1
    · exact h.trans R.geometry.movie_window.2

end OrientedScheduledRunPacket

end ContinuousRectangleTilings