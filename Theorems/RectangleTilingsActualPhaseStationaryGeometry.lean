import Theorems.RectangleTilingsActualPhaseStationaryBlocks

/-! Transfer the exact stationary block guards to the global
movie-first chart used by the grouped target solver. -/

set_option autoImplicit false
set_option maxHeartbeats 3800000
noncomputable section

namespace ContinuousRectangleTilings

open ProjectedRodExterior
open scoped Classical

theorem HasRegularEndpoints.reindex_phase {m n : ℕ} {A B : HalfOpenLatticeBox n} {C : ℕ}
    (h : HasRegularEndpoints A C B) (e : Fin m ≃ Fin n) :
    HasRegularEndpoints (A.reindex e) C (B.reindex e) := fun j => h (e j)

theorem ProjectedRodExterior.NonspanningTwo.reindex_phase {A B : HalfOpenLatticeBox 3}
    (h : NonspanningTwo A B) (e : Fin 3 ≃ Fin 3) : NonspanningTwo (A.reindex e) (B.reindex e) := by
  obtain ⟨j, k, hjk, hj, hk⟩ := h
  refine ⟨e.symm j, e.symm k, e.symm.injective.ne hjk, ?_, ?_⟩
  · simpa only [HalfOpenLatticeBox.reindex, reindexSite_apply, e.apply_symm_apply] using hj
  · simpa only [HalfOpenLatticeBox.reindex, reindexSite_apply, e.apply_symm_apply] using hk

theorem phaseStationaryProjected_complement_nonempty {ι : Type} (I : Finset ι)
    (A : HalfOpenLatticeBox 2) (obstacle : ι → HalfOpenLatticeBox 2)
    (time : ℤ) (height : ℕ) (hHeight : 0 < height)
    (hPlanar : (A.finsetCells \ I.biUnion (fun p => (obstacle p).finsetCells)).Nonempty) :
    ((tailPrismBox time height A).finsetCells \
      I.biUnion (fun p => (tailPrismBox time height (obstacle p)).finsetCells)).Nonempty := by
  obtain ⟨x, hx⟩ := hPlanar
  obtain ⟨hA, hAvoid⟩ := Finset.mem_sdiff.mp hx
  let u : Site 3 := Fin.cons time x
  have hu : (fun j : Fin 2 => u j.succ) = x := by funext j; exact Fin.cons_succ _ _ _
  refine ⟨u, Finset.mem_sdiff.mpr ⟨?_, ?_⟩⟩
  · rw [← tailPrismCells_box, mem_tailPrismCells, hu]
    exact ⟨le_rfl, lt_add_of_pos_right _ (Int.natCast_pos.mpr hHeight), hA⟩
  · intro h
    obtain ⟨p, hp, h⟩ := Finset.mem_biUnion.mp h
    rw [← tailPrismCells_box, mem_tailPrismCells, hu] at h
    exact hAvoid (Finset.mem_biUnion.mpr ⟨p, hp, h.2.2⟩)

theorem phaseStationaryNativeGeometry {ι : Type} (I : Finset ι)
    (A : HalfOpenLatticeBox 3) (W : ι → HalfOpenLatticeBox 3)
    (movie : Fin 4) (axis : Fin 3) (time : ℤ) (height C : ℕ) (hHeight : 0 < height)
    (hC : 0 < C) (hFit : C ≤ height)
    (hGrid : ∀ p ∈ I, ∀ j ≠ axis,
      ∃ lo ≤ regularBoxWidth A j / C, ∃ hi ≤ regularBoxWidth A j / C,
        (W p).lower j = regularIntervalCut (A.lower j) (regularBoxWidth A j) C lo ∧
        (W p).upper j = regularIntervalCut (A.lower j) (regularBoxWidth A j) C hi) :
    let target := movie.succAbove axis
    let e := phaseMovieFirstEquiv movie axis
    let f := phaseLateralEquiv movie axis e (phaseMovieFirstEquiv_spec movie axis)
    let lateral := phaseLateralBox A axis f
    let frame (p : ι) := phaseLateralBox (W p) axis f
    let base := (projectedLatticeBox (extrudedBox movie time height A) target).reindex e
    let box (p : ι) := (projectedLatticeBox (extrudedBox movie time height (W p)) target).reindex e
    RegionPathConnected LatticeUnitAdjacent (lateral.cells \ ((I.biUnion fun p => (frame p).finsetCells) : Set (Site 2))) →
    (lateral.finsetCells \ I.biUnion (fun p => (frame p).finsetCells)).Nonempty →
    (∀ p ∈ I, HasRegularEndpoints base C (box p)) ∧
      RegionPathConnected LatticeUnitAdjacent (base.cells \ ((I.biUnion fun p => (box p).finsetCells) : Set (Site 3))) ∧
      (base.finsetCells \ I.biUnion (fun p => (box p).finsetCells)).Nonempty := by
  intro target e f lateral frame base box hPath hNonempty
  refine ⟨fun p hp => (HasRegularEndpoints.projected_stationary_phase hC movie axis time height hFit
    (hGrid p hp)).reindex_phase e, ?_, ?_⟩
  all_goals
    have hBase : base = tailPrismBox time height lateral :=
      projected_stationary_phase_movieFirst movie axis e (phaseMovieFirstEquiv_spec movie axis) time height A
    have hW : box = fun p => tailPrismBox time height (frame p) := by
      funext p
      exact projected_stationary_phase_movieFirst movie axis e (phaseMovieFirstEquiv_spec movie axis) time height (W p)
    rw [hBase, hW]
  · exact phaseStationaryProjected_complement_connected I lateral frame time height hPath
  · exact phaseStationaryProjected_complement_nonempty I lateral frame time height hHeight hNonempty

theorem projected_stationary_phase_foreign_geometry_movieFirst (A B : HalfOpenLatticeBox 3)
    (movie : Fin 4) (axis : Fin 3) (time : ℤ) (height : ℕ) (wide wall : ℤ)
    (hAtlas : let target := movie.succAbove axis
      let base := projectedLatticeBox (extrudedBox movie time height A) target
      let plate := projectedLatticeBox (extrudedBox movie time height B) target
      plate.IsNestedIn base ∧
        (∀ j, wide ≤ plate.upper j - plate.lower j) ∧
        (∀ j, (plate.lower j = base.lower j ∨ wall ≤ plate.lower j - base.lower j) ∧
          (plate.upper j = base.upper j ∨ wall ≤ base.upper j - plate.upper j)) ∧ NonspanningTwo base plate) :
    let target := movie.succAbove axis
    let e := phaseMovieFirstEquiv movie axis
    let base := (projectedLatticeBox (extrudedBox movie time height A) target).reindex e
    let plate := (projectedLatticeBox (extrudedBox movie time height B) target).reindex e
    plate.IsNestedIn base ∧
      (∀ j, wide ≤ plate.upper j - plate.lower j) ∧
      (∀ j, (plate.lower j = base.lower j ∨ wall ≤ plate.lower j - base.lower j) ∧
        (plate.upper j = base.upper j ∨ wall ≤ base.upper j - plate.upper j)) ∧ NonspanningTwo base plate := by
  intro target e base plate
  obtain ⟨hN, hW, hWall, hSpan⟩ := hAtlas
  exact ⟨hN.reindex e, fun j => hW (e j), fun j => hWall (e j), hSpan.reindex_phase e⟩

end ContinuousRectangleTilings

