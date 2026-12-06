import Theorems.RectangleTilingsTransverseNativeComb
import Theorems.RectangleTilingsRegularInnerLeadChart

/-! Transport the actual coarse chart and core back to physical axes. -/
set_option autoImplicit false
set_option maxHeartbeats 1700000
noncomputable section

namespace ContinuousRectangleTilings

theorem disjoint_reindexRegion (e : Fin 3 ≃ Fin 3) {U V : Finset (Site 3)} (h : Disjoint U V) :
    Disjoint (reindexRegion e U) (reindexRegion e V) := by
  apply Finset.disjoint_left.mpr
  intro x hx hy
  exact Finset.disjoint_left.mp h ((mem_reindexRegion e U x).mp hx) ((mem_reindexRegion e V x).mp hy)

/-- Indexing, literal marked cells and root are preserved under the
coordinate permutation used to build the transverse comb. -/
def ExteriorFatChart.reindex {g : ℤ} {U : Finset (Site 3)}
    (A : ExteriorFatChart g U) (e : Fin 3 ≃ Fin 3) : ExteriorFatChart g (reindexRegion e U) where
  count := A.count
  cell v := (A.cell v).reindex e
  root := A.root
  cover := by
    simp only [HalfOpenLatticeBox.reindex_finsetCells, ← reindexRegion_biUnion, A.cover]
  disjoint := by
    intro u v hne
    apply Set.disjoint_left.mpr
    intro x hx hy
    have hm (Q : HalfOpenLatticeBox 3) (h : x ∈ (Q.reindex e).cells) :
        (reindexSite e).symm x ∈ Q.cells := by
      have hh := ((Q.reindex e).mem_finsetCells_iff x).mpr h
      rw [HalfOpenLatticeBox.reindex_finsetCells] at hh
      exact (Q.mem_finsetCells_iff _).mp ((mem_reindexRegion e _ x).mp hh)
    exact Set.disjoint_left.mp (A.disjoint hne) (hm (A.cell u) hx) (hm (A.cell v) hy)
  width v j := A.width v (e j)
  connected v := by
    have h := A.connected v
    induction h with
    | refl => exact .refl
    | tail _ hTail ih => exact ih.tail (fatRectangularFaceAdjacent_reindex e hTail)

def CohortCoreCover.reindex {M width : ℕ} {U : Finset (Site 3)}
    (C : CohortCoreCover M width U) (e : Fin 3 ≃ Fin 3) : CohortCoreCover M width (reindexRegion e U) where
  count := C.count
  box v := (C.box v).reindex e
  fat v j := C.fat v (e j)
  periodic := by
    intro v
    obtain ⟨axis, h⟩ := C.periodic v
    refine ⟨e.symm axis, fun j hj => h (e j) ?_⟩
    exact fun eq => hj (e.injective (eq.trans (e.apply_symm_apply axis).symm))
  disjoint := by
    intro u v hne
    rw [HalfOpenLatticeBox.reindex_finsetCells, HalfOpenLatticeBox.reindex_finsetCells]
    exact disjoint_reindexRegion e (C.disjoint hne)
  cover := by
    simp only [HalfOpenLatticeBox.reindex_finsetCells, ← reindexRegion_biUnion, C.cover]

end ContinuousRectangleTilings
