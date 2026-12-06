import Theorems.RectangleTilingsLiteralMovieClipReadback
import Theorems.RectangleTilingsTerminalStreamCharge

/-! Split the cap-only movie's true original charge among its actual
left machine, right cap, and right machine source keys. -/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings.ProjectedArray.LiteralMoviePorts

open scoped BigOperators Classical

variable {P : Finset (Box 4)} {M : ℕ+} {movie : Fin 4}

theorem trueCharge_eq_sum_originalKeys {face : ℤ} {upper bound : ℕ}
    {forward : Bool} {U : Finset (Site 4)} (S : LiteralMoviePorts M movie face upper bound forward U) :
    finiteRegionCharge P U = ∑ p : Fin S.count, finiteRegionCharge P (S.asPeriodicMovieClip p).movieCells := by
  calc
    _ = finiteRegionCharge P (Finset.univ.biUnion fun p => (S.asPeriodicMovieClip p).movieCells) :=
      (congrArg (finiteRegionCharge P) S.asPeriodicMovieClip_cover).symm
    _ = _ := by
      unfold finiteRegionCharge
      apply Finset.sum_biUnion
      intro p _ q _ hpq
      simpa only [S.asPeriodicMovieClip_cells] using S.disjoint hpq

theorem capOnlyCollector_source_sum {first last cap : ℤ}
    {rUpper rBound fUpper fBound bUpper bBound : ℕ} {U F B : Finset (Site 4)}
    (rightCap : LiteralMoviePorts M movie cap rUpper rBound false U)
    (forward : LiteralMoviePorts M movie first fUpper fBound true F)
    (backward : LiteralMoviePorts M movie last bUpper bBound false B)
    (hOrder : first ≤ last) (hZero : finiteRegionCharge P U + finiteRegionCharge P (F ∪ B) = 0) :
    let sourceL := fun p : Fin forward.count => (forward.asPeriodicMovieClip p).movieCells
    let sourceR := Sum.elim (fun p : Fin rightCap.count => (rightCap.asPeriodicMovieClip p).movieCells)
      (fun p : Fin backward.count => (backward.asPeriodicMovieClip p).movieCells)
    (∑ p, finiteRegionCharge P (sourceL p)) + (∑ p, finiteRegionCharge P (sourceR p)) = 0 := by
  intro sourceL sourceR
  have hDis : Disjoint F B := by
    apply Finset.disjoint_left.mpr
    intro u hf hb
    rw [← forward.cover] at hf
    rw [← backward.cover] at hb
    obtain ⟨p, _, hp⟩ := Finset.mem_biUnion.mp hf
    obtain ⟨q, _, hq⟩ := Finset.mem_biUnion.mp hb
    have h₁ := ((forward.box p).mem_finsetCells_iff u).mp hp movie
    have h₂ := ((backward.box q).mem_finsetCells_iff u).mp hq movie
    have e₁ : (forward.box p).upper movie = first := forward.on_face p
    have e₂ : (backward.box q).lower movie = last := backward.on_face q
    omega
  rw [finiteRegionCharge_union _ _ _ hDis] at hZero
  have hSumR : (∑ p, finiteRegionCharge P (sourceR p)) = finiteRegionCharge P U + finiteRegionCharge P B := by
    rw [Fintype.sum_sum_type, rightCap.trueCharge_eq_sum_originalKeys, backward.trueCharge_eq_sum_originalKeys]
    rfl
  have hSumL : (∑ p, finiteRegionCharge P (sourceL p)) = finiteRegionCharge P F :=
    forward.trueCharge_eq_sum_originalKeys.symm
  rw [hSumL, hSumR]
  rwa [add_left_comm] at hZero

end ContinuousRectangleTilings.ProjectedArray.LiteralMoviePorts
