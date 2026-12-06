import Theorems.RectangleTilingsScheduledCapLookahead
import Theorems.RectangleTilingsMixedCapActualMachine

/-! A cap's actual ports clear both kinds of native event workspace. -/

set_option autoImplicit false

namespace ContinuousRectangleTilings.ProjectedArray.LiteralMoviePorts

variable {P : Finset (Box 4)} {M : ℕ+} {movie : Fin 4} {scale : ℕ} {face : ℤ}
  {upper bound : ℕ} {forward : Bool} {U : Finset (Site 4)}

theorem footprint_positive (S : LiteralMoviePorts M movie face upper bound forward U)
    (p : Fin S.count) (j : Fin 3) : (S.footprint p).lower j < (S.footprint p).upper j := by
  change (S.box p).lower (movie.succAbove j) < (S.box p).upper (movie.succAbove j)
  by_cases he : movie.succAbove j = S.normal p
  · rw [he]
    exact S.normal_pos p
  · exact sub_pos.mp (S.transverse p (movie.succAbove j) he).1

theorem footprint_nested_of_subset_slab (S : LiteralMoviePorts M movie face upper bound forward U)
    (base : HalfOpenLatticeBox 3) (start : ℤ) (height : ℕ)
    (hU : U ⊆ extrudedRegion movie start height base.finsetCells) (p : Fin S.count) :
    (S.footprint p).IsNestedIn base := by
  apply HalfOpenLatticeBox.isNestedIn_of_positive_cells_subset (S.footprint_positive p)
  intro v hv
  have hCell := (S.footprint_mem_iff p v).mp hv
  have hInside : (movie.insertNth (nearMovieLevel face forward) v : Site 4) ∈ U := by
    rw [← S.cover]
    exact Finset.mem_biUnion.mpr ⟨p, Finset.mem_univ _, hCell⟩
  simpa only [Fin.removeNth_insertNth] using ((mem_extrudedRegion _ _ _ _ _).mp (hU hInside)).2.2

/-- Temporary guard enclosures have zero outlets in the enlarged cap.
The exact stage supplies the nesting needed for the guarded separation. -/
theorem clear_capLookahead_of_stage {A F G E : HalfOpenLatticeBox 3}
    (S : LiteralMoviePorts M movie face upper bound forward U)
    {start : ℤ} {height width margin reach : ℕ}
    {input output : ArrayBoundary P movie scale} {physical : Finset (Site 4)}
    (stage : PositiveArrayStage A.finsetCells input output (physical ∪ U) start height)
    (extent : CapLookaheadExtent M A F G E width margin reach)
    (hPorts : ∀ p, (S.footprint p).SeparatedBy E 0) :
    ∀ p, (S.footprint p).SeparatedBy G (width : ℤ) := by
  intro p
  have hSub : U ⊆ extrudedRegion movie start height A.finsetCells :=
    Finset.subset_union_right.trans stage.reserveSubset
  exact extent.guardClear (S.footprint p) (S.footprint_nested_of_subset_slab A start height hSub p)
    (S.footprint_positive p) (hPorts p)

/-- An active owner's guard remains within the extra clearance from its
raw cap footprint that the same positive cap reserved. -/
theorem clear_activeNativeGuard {F G : HalfOpenLatticeBox 3}
    (S : LiteralMoviePorts M movie face upper bound forward U)
    (clearance reach : ℤ)
    (hPorts : ∀ p, (S.footprint p).SeparatedBy F (clearance + reach))
    (hGuard : ∀ j, F.lower j - G.lower j ≤ reach ∧ G.upper j - F.upper j ≤ reach) :
    ∀ p, (S.footprint p).SeparatedBy G clearance := by
  intro p
  have h := hPorts p
  rw [show clearance + reach = clearance + 0 + reach by simp] at h
  exact h.expanded_both (fun j => by simp) hGuard

end ContinuousRectangleTilings.ProjectedArray.LiteralMoviePorts
