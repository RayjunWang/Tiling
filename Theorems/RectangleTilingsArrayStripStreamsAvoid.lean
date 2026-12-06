import Theorems.RectangleTilingsLiteralMoviePortFootprints

/-! Keep every projected array footprint clear of the literal stream outlets. -/

set_option autoImplicit false
set_option maxHeartbeats 1950000
noncomputable section

namespace ContinuousRectangleTilings.ProjectedArray

variable {P : Finset (Box 4)}

/-- A strip outlet avoids all live array lanes in its own strip by the
upper-region readback and all other strips by disjointness. -/
theorem groupedArrayStripPorts_avoid_arrayFootprints {κ ι : Type*} [Fintype κ] [DecidableEq κ]
    (M : ℕ+) (movie : Fin 4) (upper bound scale : ℕ) (top : ℤ)
    (I : Finset ι) (label : ι → κ) (a : ι → Atom P)
    (C : κ → Finset (Site 3)) (ports : κ → Finset (Site 4)) :
    let row (q : κ) := I.filter (fun p => label p = q)
    Pairwise (fun q r => Disjoint (C q) (C r)) →
    (∀ p ∈ I, (arrayFootprint movie (a p) scale).finsetCells ⊆ C (label p)) →
    (∀ q, ports q = ∅ ∨ ∃ cut : ℤ,
      ∃ R : GroupedArrayTopExports P M movie upper bound cut top
        (C q \ arrayRowBase movie scale (fun j => a ((row q).equivFin.symm j).val)),
      ports q = R.region) →
    ∀ u ∈ (Finset.univ : Finset κ).biUnion ports,
      movie.removeNth u ∉ I.biUnion (fun p => (arrayFootprint movie (a p) scale).finsetCells) := by
  classical
  intro row hCells hPosition hData u hu hArray
  obtain ⟨q, _, hPort⟩ := Finset.mem_biUnion.mp hu
  obtain ⟨p, hp, hFoot⟩ := Finset.mem_biUnion.mp hArray
  rcases hData q with he | ⟨cut, R, hR⟩
  · simp [he] at hPort
  rw [hR] at hPort
  have hProjection := ((mem_extrudedRegion _ _ _ _ _).mp (R.contained hPort)).2.2
  obtain ⟨hU, hA⟩ := Finset.mem_sdiff.mp hProjection
  by_cases hLabel : label p = q
  · have hq : p ∈ row q := Finset.mem_filter.mpr ⟨hp, hLabel⟩
    let e : Fin (row q).card ≃ ↥(row q) := (row q).equivFin.symm
    apply hA
    apply Finset.mem_biUnion.mpr
    refine ⟨e.symm ⟨p, hq⟩, Finset.mem_univ _, ?_⟩
    have hEq := e.apply_symm_apply ⟨p, hq⟩
    change movie.removeNth u ∈ (arrayFootprint movie (a (e (e.symm ⟨p, hq⟩)).val) scale).finsetCells
    rw [hEq]
    exact hFoot
  · exact Finset.disjoint_left.mp (hCells hLabel) (hPosition p hp hFoot) hU

end ContinuousRectangleTilings.ProjectedArray

