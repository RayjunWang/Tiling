import Theorems.RectangleTilingsOrientedScheduledRuns
import Theorems.RectangleTilingsLiteralMoviePortsUnion
import Theorems.RectangleTilingsLiteralMovieClipReadback
import Theorems.RectangleTilingsFatFaceClearance

/-! Literal source exports for an arbitrary allowed run orientation,
including exact batch readback and harmless owner-band reindexing. -/

set_option autoImplicit false
set_option maxHeartbeats 3800000
noncomputable section

namespace ContinuousRectangleTilings

open ProjectedArray

namespace OrientedScheduledRunPacket

variable {P : Finset (Box 4)} {A B : HalfOpenLatticeBox 4} {movie normal : Fin 4}
    {M : ℕ+} {bottom top expansion a K : ℕ} {band : EventInterval} {forward : Bool}
    (R : OrientedScheduledRunPacket P A B movie normal M bottom top expansion a K band forward)

def exportWidth (_R : OrientedScheduledRunPacket P A B movie normal M bottom top expansion a K band forward) : ℕ :=
  max expansion (band.width + bottom + top)

theorem port_positive (ha : 0 < a) (hNormal : B.lower normal < B.upper normal) (p : Fin R.count) :
    ∀ j, (R.port p).lower j < (R.port p).upper j := by
  intro j
  by_cases hj : j = normal
  · subst j
    rw [(R.port_geometry p).1, (R.port_geometry p).2.1]
    exact hNormal
  · have h := (R.port_geometry p).2.2.2 j hj
    have ha' : (0 : ℤ) < a := Int.natCast_pos.mpr ha
    omega

theorem port_nested_reserve (ha : 0 < a) (hNormal : B.lower normal < B.upper normal) (p : Fin R.count) :
    (R.port p).IsNestedIn R.reserve := by
  have hSub : (R.port p).finsetCells ⊆ R.reserve.finsetCells := by
    intro x hx
    exact R.footprint (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨p, Finset.mem_univ _, hx⟩))
  have h := HalfOpenLatticeBox.endpoint_bounds_of_finset_subset (R.port_positive ha hNormal p) hSub
  exact fun j => ⟨(h j).1, (R.port_positive ha hNormal p j).le, (h j).2⟩

theorem port_upper_bound (ha : 0 < a) (hNormal : B.lower normal < B.upper normal)
    (p : Fin R.count) (j : Fin 4) (hj : j ≠ normal) :
    (R.port p).upper j - (R.port p).lower j ≤ (R.exportWidth : ℤ) := by
  have hn := R.port_nested_reserve ha hNormal p j
  by_cases hm : j = movie
  · subst j
    have hw := runBand_width A movie bottom top band
    have hb := R.geometry.in_band
    have hMax : ((band.width + bottom + top : ℕ) : ℤ) ≤ R.exportWidth := Int.ofNat_le.mpr (le_max_right _ _)
    omega
  · have hw := R.geometry.transverse_width j hm hj
    have hMax : (expansion : ℤ) ≤ R.exportWidth := Int.ofNat_le.mpr (le_max_left _ _)
    omega

/-- The complete actual port union sits on the true selected interior
event face. Original raw normal endpoints and all cells are unchanged. -/
def sourcePorts (ha : 0 < a) (hNormal : B.lower normal < B.upper normal) (hNe : normal ≠ movie)
    (hAllowed : if forward then B.upper movie ≠ A.upper movie else B.lower movie ≠ A.lower movie) :
    LiteralMoviePorts M movie (if forward then band.upper else band.lower) R.exportWidth K forward R.ports where
  count := R.count
  count_le := R.count_le
  box := R.port
  normal := fun _ => normal
  normal_ne := fun _ => hNe
  normal_pos := fun p => by rw [(R.port_geometry p).1, (R.port_geometry p).2.1]; exact hNormal
  periodic := fun p => by
    have h := R.periodic_base normal hNe
    rw [R.geometry.normal_exact.1, R.geometry.normal_exact.2] at h
    simpa only [(R.port_geometry p).1, (R.port_geometry p).2.1] using h
  transverse := fun p j hj => ⟨sub_pos.mpr (R.port_positive ha hNormal p j), R.port_upper_bound ha hNormal p j hj⟩
  on_face := by
    intro p
    have h := (R.port_geometry p).2.2.1
    cases forward
    · change B.lower movie ≠ A.lower movie at hAllowed
      have hw := R.geometry.movie_window.1
      rw [directionalRunWindowLower, if_neg hAllowed] at hw
      simpa only [Bool.false_eq_true, if_false, hw] using h
    · change B.upper movie ≠ A.upper movie at hAllowed
      have hw := R.geometry.movie_window.2
      rw [directionalRunWindowUpper, if_neg hAllowed] at hw
      simpa only [if_true, hw] using h
  disjoint := R.port_disjoint
  cover := rfl

/-- Reindex the already selected owner band. Every physical projection
of the packet is preserved; only its dependent type is transported. -/
def reband {β : Type} (bands : β → EventInterval) (direction : β → Bool) {owner target : β}
    (he : owner = target)
    (Q : OrientedScheduledRunPacket P A B movie normal M bottom top expansion a K (bands owner) (direction owner)) :
    OrientedScheduledRunPacket P A B movie normal M bottom top expansion a K (bands target) (direction target) := by
  subst target
  exact Q

theorem reband_ports {β : Type} (bands : β → EventInterval) (direction : β → Bool) {owner target : β}
    (he : owner = target)
    (Q : OrientedScheduledRunPacket P A B movie normal M bottom top expansion a K (bands owner) (direction owner)) :
    (reband bands direction he Q).ports = Q.ports := by subst target; rfl

end OrientedScheduledRunPacket

namespace ProjectedArray.LiteralMoviePorts

open scoped Classical

/-- The standard finite batch keeps each actual port box and axis. -/
theorem biUnion_original_port {M : ℕ+} {movie : Fin 4} {face : ℤ} {upper bound : ℕ} {forward : Bool}
    {κ : Type} [Fintype κ] (U : κ → Finset (Site 4))
    (S : ∀ c, LiteralMoviePorts M movie face upper bound forward (U c))
    (hSep : Pairwise fun c d => Disjoint (U c) (U d)) (c : κ) (j : Fin (S c).count) :
    ∃ p : Fin (biUnion U S hSep).count,
      (biUnion U S hSep).box p = (S c).box j ∧ (biUnion U S hSep).normal p = (S c).normal j := by
  let ξ := Σ c, Fin (S c).count
  let e : Fin (Fintype.card ξ) ≃ ξ := (Fintype.equivFin ξ).symm
  refine ⟨e.symm ⟨c, j⟩, ?_, ?_⟩
  · change (S (e (e.symm ⟨c, j⟩)).1).box (e (e.symm ⟨c, j⟩)).2 = _
    rw [e.apply_symm_apply]
  · change (S (e (e.symm ⟨c, j⟩)).1).normal (e (e.symm ⟨c, j⟩)).2 = _
    rw [e.apply_symm_apply]

end ProjectedArray.LiteralMoviePorts
end ContinuousRectangleTilings
