import Theorems.RectangleTilingsLiteralGroupedMoviePorts

/-! Literal footprints of all outlets sharing a movie face. -/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings.ProjectedArray.LiteralMoviePorts

variable {M : ℕ+} {movie : Fin 4} {face : ℤ} {upper bound : ℕ} {forward : Bool} {U : Finset (Site 4)}

def footprint (S : LiteralMoviePorts M movie face upper bound forward U) (j : Fin S.count) :
    HalfOpenLatticeBox 3 := projectedLatticeBox (S.box j) movie

def nearMovieLevel (face : ℤ) (forward : Bool) : ℤ := if forward then face - 1 else face

/-- Every projected footprint has its full literal slice on the inward
face. This fixes the carrier before it is extended or transported. -/
theorem footprint_mem_iff (S : LiteralMoviePorts M movie face upper bound forward U)
    (j : Fin S.count) (v : Site 3) :
    v ∈ (S.footprint j).finsetCells ↔
      (movie.insertNth (nearMovieLevel face forward) v : Site 4) ∈ (S.box j).finsetCells := by
  have hNE : movie ≠ S.normal j := (S.normal_ne j).symm
  have hWidth := (S.transverse j movie hNE).1
  have hAt := S.on_face j
  constructor
  · intro hv
    apply ((S.box j).mem_finsetCells_iff _).mpr
    intro k
    by_cases h : k = movie
    · subst k
      simp only [Fin.insertNth_apply_same]
      cases forward
      · simp only [Bool.false_eq_true, if_false, nearMovieLevel] at hAt ⊢
        omega
      · simp only [if_true, nearMovieLevel] at hAt ⊢
        omega
    · obtain ⟨p, rfl⟩ := Fin.exists_succAbove_eq h
      simpa only [Fin.insertNth_apply_succAbove] using ((S.footprint j).mem_finsetCells_iff _).mp hv p
  · intro hv
    apply ((S.footprint j).mem_finsetCells_iff _).mpr
    intro k
    simpa only [Fin.insertNth_apply_succAbove] using ((S.box j).mem_finsetCells_iff _).mp hv (movie.succAbove k)

theorem footprints_pairwiseDisjoint (S : LiteralMoviePorts M movie face upper bound forward U) :
    Pairwise fun j k => Disjoint (S.footprint j).finsetCells (S.footprint k).finsetCells := by
  intro j k h
  apply Finset.disjoint_left.mpr
  intro v hv hw
  exact Finset.disjoint_left.mp (S.disjoint h) ((S.footprint_mem_iff j v).mp hv) ((S.footprint_mem_iff k v).mp hw)

theorem footprint_avoids (S : LiteralMoviePorts M movie face upper bound forward U) (D : Finset (Site 3))
    (hAvoid : ∀ u ∈ U, movie.removeNth u ∉ D) (j : Fin S.count) :
    Disjoint (S.footprint j).finsetCells D := by
  apply Finset.disjoint_left.mpr
  intro v hv hd
  have hm := (S.footprint_mem_iff j v).mp hv
  have hu : (movie.insertNth (nearMovieLevel face forward) v : Site 4) ∈ U := by
    rw [← S.cover]
    exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, hm⟩
  exact hAvoid _ hu (by simpa only [Fin.removeNth_insertNth] using hd)

end ContinuousRectangleTilings.ProjectedArray.LiteralMoviePorts

