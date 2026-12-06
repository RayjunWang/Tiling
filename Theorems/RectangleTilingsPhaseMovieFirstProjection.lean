import Theorems.RectangleTilingsPhaseProjectedBoxGeometry
import Theorems.RectangleTilingsPhaseAxisRotation
import Theorems.RectangleTilingsStationaryPhasePaths

/-! In movie-first coordinates, a projected stationary box is the
movie prism over its two literal lateral coordinates. -/

set_option autoImplicit false
set_option maxHeartbeats 3600000
noncomputable section

namespace ContinuousRectangleTilings

private theorem exists_phaseLateralCoordinate (movie : Fin 4) (axis : Fin 3)
    (e : Fin 3 ≃ Fin 3) (hMovie : (movie.succAbove axis).succAbove (e 0) = movie)
    (j : Fin 2) :
    ∃ k : Fin 2, movie.succAbove (axis.succAbove k) = (movie.succAbove axis).succAbove (e j.succ) := by
  let target := movie.succAbove axis
  let coordinate := target.succAbove (e j.succ)
  have hNotMovie : coordinate ≠ movie := by
    intro h
    have he : e j.succ = e 0 := Fin.succAbove_right_injective (h.trans hMovie.symm)
    exact (Fin.succ_ne_zero j) (e.injective he)
  obtain ⟨q, hq⟩ := Fin.exists_succAbove_eq hNotMovie
  have hq' : q ≠ axis := by
    intro h
    have he : coordinate = target := hq.symm.trans (congrArg movie.succAbove h)
    exact (Fin.succAbove_ne _ _) he
  obtain ⟨k, hk⟩ := Fin.exists_succAbove_eq hq'
  exact ⟨k, (congrArg movie.succAbove hk).trans hq⟩

def phaseLateralEquiv (movie : Fin 4) (axis : Fin 3) (e : Fin 3 ≃ Fin 3)
    (hMovie : (movie.succAbove axis).succAbove (e 0) = movie) : Fin 2 ≃ Fin 2 := by
  let f (j : Fin 2) := (exists_phaseLateralCoordinate movie axis e hMovie j).choose
  have hF (j : Fin 2) : movie.succAbove (axis.succAbove (f j)) =
      (movie.succAbove axis).succAbove (e j.succ) :=
    (exists_phaseLateralCoordinate movie axis e hMovie j).choose_spec
  have hInj : Function.Injective f := by
    intro l r h
    have he : e l.succ = e r.succ := Fin.succAbove_right_injective (by rw [← hF l, ← hF r, h])
    exact Fin.succ_injective _ (e.injective he)
  exact Equiv.ofBijective f ⟨hInj, Finite.surjective_of_injective hInj⟩

theorem phaseLateralEquiv_spec (movie : Fin 4) (axis : Fin 3) (e : Fin 3 ≃ Fin 3)
    (hMovie : (movie.succAbove axis).succAbove (e 0) = movie) (j : Fin 2) :
    movie.succAbove (axis.succAbove (phaseLateralEquiv movie axis e hMovie j)) =
      (movie.succAbove axis).succAbove (e j.succ) :=
  (exists_phaseLateralCoordinate movie axis e hMovie j).choose_spec

def phaseLateralBox (B : HalfOpenLatticeBox 3) (axis : Fin 3) (e : Fin 2 ≃ Fin 2) :
    HalfOpenLatticeBox 2 :=
  ⟨fun j => B.lower (axis.succAbove (e j)), fun j => B.upper (axis.succAbove (e j))⟩

theorem projected_stationary_phase_movieFirst (movie : Fin 4) (axis : Fin 3) (e : Fin 3 ≃ Fin 3)
    (hMovie : (movie.succAbove axis).succAbove (e 0) = movie)
    (time : ℤ) (height : ℕ) (B : HalfOpenLatticeBox 3) :
    (projectedLatticeBox (extrudedBox movie time height B) (movie.succAbove axis)).reindex e =
      tailPrismBox time height (phaseLateralBox B axis (phaseLateralEquiv movie axis e hMovie)) := by
  apply HalfOpenLatticeBox.ext <;> funext j
  · refine Fin.cases ?_ (fun k => ?_) j
    · change (extrudedBox movie time height B).lower ((movie.succAbove axis).succAbove (e 0)) = time
      rw [hMovie, extrudedBox_normal_lower]
    · change (extrudedBox movie time height B).lower ((movie.succAbove axis).succAbove (e k.succ)) =
        B.lower (axis.succAbove (phaseLateralEquiv movie axis e hMovie k))
      rw [← phaseLateralEquiv_spec movie axis e hMovie k, extrudedBox_transverse_lower]
  · refine Fin.cases ?_ (fun k => ?_) j
    · change (extrudedBox movie time height B).upper ((movie.succAbove axis).succAbove (e 0)) = time + (height : ℤ)
      rw [hMovie, extrudedBox_normal_upper]
    · change (extrudedBox movie time height B).upper ((movie.succAbove axis).succAbove (e k.succ)) =
        B.upper (axis.succAbove (phaseLateralEquiv movie axis e hMovie k))
      rw [← phaseLateralEquiv_spec movie axis e hMovie k, extrudedBox_transverse_upper]

theorem phaseStationaryProjected_complement_connected {ι : Type} (I : Finset ι)
    (A : HalfOpenLatticeBox 2) (obstacle : ι → HalfOpenLatticeBox 2) (time : ℤ) (height : ℕ)
    (hPath : RegionPathConnected LatticeUnitAdjacent
      (A.cells \ ((I.biUnion fun p => (obstacle p).finsetCells) : Set (Site 2)))) :
    RegionPathConnected LatticeUnitAdjacent ((tailPrismBox time height A).cells \
      ((I.biUnion fun p => (tailPrismBox time height (obstacle p)).finsetCells) : Set (Site 3))) := by
  classical
  let planar := A.cells \ ((I.biUnion fun p => (obstacle p).finsetCells) : Set (Site 2))
  have hExact : (tailPrismBox time height A).cells \
      ((I.biUnion fun p => (tailPrismBox time height (obstacle p)).finsetCells) : Set (Site 3)) =
      {u : Site 3 | time ≤ u 0 ∧ u 0 < time + (height : ℤ) ∧ (0 : Fin 3).removeNth u ∈ planar} := by
    ext u
    change (u ∈ (tailPrismBox time height A).cells ∧
      u ∉ I.biUnion (fun p => (tailPrismBox time height (obstacle p)).finsetCells)) ↔ _
    rw [← (tailPrismBox time height A).mem_finsetCells_iff u, ← tailPrismCells_box, mem_tailPrismCells]
    change ((time ≤ u 0 ∧ u 0 < time + (height : ℤ) ∧ (fun j : Fin 2 => u j.succ) ∈ A.finsetCells) ∧
      u ∉ I.biUnion (fun p => (tailPrismBox time height (obstacle p)).finsetCells)) ↔
      time ≤ u 0 ∧ u 0 < time + (height : ℤ) ∧
        ((fun j : Fin 2 => u j.succ) ∈ A.cells ∧
          (fun j : Fin 2 => u j.succ) ∉ I.biUnion (fun p => (obstacle p).finsetCells))
    rw [← A.mem_finsetCells_iff]
    have hTail {p : ι} : u ∈ (tailPrismBox time height (obstacle p)).finsetCells ↔
        time ≤ u 0 ∧ u 0 < time + (height : ℤ) ∧ (fun j : Fin 2 => u j.succ) ∈ (obstacle p).finsetCells := by
      rw [← tailPrismCells_box, mem_tailPrismCells]
    simp only [Finset.mem_biUnion, hTail]
    constructor
    · rintro ⟨⟨hl, hu, hA⟩, hAvoid⟩
      refine ⟨hl, hu, hA, ?_⟩
      rintro ⟨p, hp, h⟩
      exact hAvoid ⟨p, hp, hl, hu, h⟩
    · rintro ⟨hl, hu, hA, hAvoid⟩
      refine ⟨⟨hl, hu, hA⟩, ?_⟩
      rintro ⟨p, hp, _, _, h⟩
      exact hAvoid ⟨p, hp, h⟩
  rw [hExact]
  exact hPath.insertNth_prism 0 time (time + (height : ℤ))

end ContinuousRectangleTilings

