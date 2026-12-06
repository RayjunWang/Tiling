import Theorems.RectangleTilingsParticleStageChain
import Theorems.RectangleTilingsAmbientDenseMotion

/-! Literal boundaries for partially occupied dense macro grids. -/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings.ParticleBoundaryStages

open TypedParticle SparseDetours

def Boundary.macroSubset (p : Site 2) (a : ℕ) (ha : 0 < a) (sizes : Box 2)
    (occupied : Finset (Offset sizes)) (height : Offset sizes → ℕ) : Boundary a :=
  Boundary.ofIndexed a occupied (macroAnchorEmbedding p a ha sizes) height
    (fun {_} _ {_} _ hne => macroGridCells_pairwiseDisjoint p a ha sizes trivial trivial hne)

theorem Boundary.macroSubset_footprints (p : Site 2) (a : ℕ) (ha : 0 < a) (sizes : Box 2)
    (I : Finset (Offset sizes)) (h : Offset sizes → ℕ) :
    (Boundary.macroSubset p a ha sizes I h).footprints =
      I.biUnion (fun o => (macroCellBox p a o).finsetCells) :=
  Boundary.ofIndexed_footprints _ _ _ _ _

theorem Boundary.macroSubset_regular_footprints (p : Site 2) (a : ℕ) (ha : 0 < a) (sizes : Box 2)
    (I : Finset (Offset sizes)) (h : Offset sizes → ℕ) :
    (Boundary.macroSubset p a ha sizes I h).footprints =
      (I.map (macroCellIndex p a ha sizes).toEmbedding).biUnion
        (fun k => (regularBoxCell (macroGridBox p a sizes) a k).finsetCells) := by
  rw [Boundary.macroSubset_footprints]
  ext u
  simp only [Finset.mem_biUnion]
  constructor
  · rintro ⟨o, ho, hu⟩
    rw [macroCellBox_eq_regularCell p a ha sizes] at hu
    exact ⟨_, Finset.mem_map.mpr ⟨o, ho, rfl⟩, hu⟩
  · rintro ⟨k, hk, hu⟩
    obtain ⟨o, ho, rfl⟩ := Finset.mem_map.mp hk
    refine ⟨o, ho, ?_⟩
    rwa [macroCellBox_eq_regularCell p a ha sizes]

theorem Boundary.macroSubset_fits (p : Site 2) (a : ℕ) (ha : 0 < a) (sizes : Box 2)
    (I : Finset (Offset sizes)) (height : Offset sizes → ℕ) (base : Finset (Site 2)) (H : ℕ)
    (hbase : (macroGridBox p a sizes).finsetCells ⊆ base)
    (hH : ∀ i ∈ I, height i ≤ H) :
    (Boundary.macroSubset p a ha sizes I height).Fits base H := by
  apply Boundary.ofIndexed_fits
  intro i hi
  refine ⟨hH i hi, ?_⟩
  have hsub := regularBoxCell_subset (macroGridBox p a sizes) a ha (macroGrid_thick p a sizes)
    (macroCellIndex p a ha sizes i)
  rw [← macroCellBox_eq_regularCell p a ha sizes] at hsub
  exact hsub.trans hbase

end ContinuousRectangleTilings.ParticleBoundaryStages
