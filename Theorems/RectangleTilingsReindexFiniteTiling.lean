import Theorems.RectangleTilingsReindex
import Theorems.RectangleTilingsPuncturedBackground

/-! Reorder coordinates of a literal finite tiling and its geometry. -/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

variable {m n : ℕ}

def HalfOpenLatticeBox.reindex (B : HalfOpenLatticeBox n) (e : Fin m ≃ Fin n) : HalfOpenLatticeBox m :=
  ⟨reindexSite e B.lower, reindexSite e B.upper⟩

def reindexRegion (e : Fin m ≃ Fin n) (U : Finset (Site n)) : Finset (Site m) :=
  U.map (reindexSite e).toEquiv.toEmbedding

@[simp] theorem mem_reindexRegion (e : Fin m ≃ Fin n) (U : Finset (Site n)) (u : Site m) :
    u ∈ reindexRegion e U ↔ (reindexSite e).symm u ∈ U := by
  change u ∈ U.map (reindexSite e).toEquiv.toEmbedding ↔ _
  rw [Finset.mem_map]
  constructor
  · rintro ⟨v, hv, rfl⟩
    simpa using hv
  · intro hu
    exact ⟨(reindexSite e).symm u, hu, (reindexSite e).apply_symm_apply u⟩

theorem HalfOpenLatticeBox.reindex_finsetCells (B : HalfOpenLatticeBox n) (e : Fin m ≃ Fin n) :
    (B.reindex e).finsetCells = reindexRegion e B.finsetCells := by
  ext u
  rw [mem_reindexRegion, HalfOpenLatticeBox.mem_finsetCells_iff, HalfOpenLatticeBox.mem_finsetCells_iff]
  constructor
  · intro h i
    simpa [HalfOpenLatticeBox.reindex] using h (e.symm i)
  · intro h i
    simpa [HalfOpenLatticeBox.reindex] using h (e i)

theorem reindexRegion_sdiff (e : Fin m ≃ Fin n) (U V : Finset (Site n)) :
    reindexRegion e (U \ V) = reindexRegion e U \ reindexRegion e V := by
  ext u
  simp only [mem_reindexRegion, Finset.mem_sdiff]

theorem TwoAxisCondition.reindexPalette {P : Finset (Box n)} (hP : TwoAxisCondition P) (e : Fin m ≃ Fin n) :
    TwoAxisCondition (ContinuousRectangleTilings.reindexPalette e P) := by
  intro i j hij p q hp hq
  obtain ⟨R, hR, hi, hj⟩ := hP (e i) (e j) (fun h => hij (e.injective h)) p q hp hq
  exact ⟨reindexBox e R, Finset.mem_map.mpr ⟨R, hR, rfl⟩, hi, hj⟩

def AnchoredBox.reindex {P : Finset (Box n)} (A : AnchoredBox P) (e : Fin m ≃ Fin n) :
    AnchoredBox (reindexPalette e P) where
  tile := ⟨reindexBox e A.tile.val, Finset.mem_map.mpr ⟨A.tile.val, A.tile.property, rfl⟩⟩
  anchor := reindexSite e A.anchor

theorem AnchoredBox.reindex_finsetCells {P : Finset (Box n)} (A : AnchoredBox P) (e : Fin m ≃ Fin n) :
    (A.reindex e).finsetCells = reindexRegion e A.finsetCells := by
  ext u
  rw [mem_reindexRegion, AnchoredBox.mem_finsetCells_iff, AnchoredBox.mem_finsetCells_iff,
    AnchoredBox.mem_cells_iff_bounds, AnchoredBox.mem_cells_iff_bounds]
  constructor
  · intro h i
    simpa [AnchoredBox.reindex, reindexBox] using h (e.symm i)
  · intro h i
    simpa [AnchoredBox.reindex, reindexBox] using h (e i)

/-- The ambient permutation is applied to the entire palette together
with the sites, so the new partition still uses only its specified tiles. -/
theorem FiniteRegionTiling.reindex {P : Finset (Box n)} {U : Finset (Site n)}
    (h : FiniteRegionTiling P U) (e : Fin m ≃ Fin n) :
    FiniteRegionTiling (reindexPalette e P) (reindexRegion e U) := by
  classical
  obtain ⟨T, hSep, rfl⟩ := h
  let S := T.image (fun A => A.reindex e)
  refine ⟨S, ?_, ?_⟩
  · intro A hA B hB hNe
    obtain ⟨A', hA', rfl⟩ := Finset.mem_image.mp hA
    obtain ⟨B', hB', rfl⟩ := Finset.mem_image.mp hB
    change Disjoint (A'.reindex e).finsetCells (B'.reindex e).finsetCells
    rw [A'.reindex_finsetCells, B'.reindex_finsetCells]
    apply Finset.disjoint_left.mpr
    intro u hu hv
    exact Finset.disjoint_left.mp (hSep hA' hB' (fun h => hNe (by rw [h])))
      ((mem_reindexRegion _ _ _).mp hu) ((mem_reindexRegion _ _ _).mp hv)
  · ext u
    rw [mem_reindexRegion]
    simp only [Finset.mem_biUnion]
    constructor
    · rintro ⟨A, hA, hU⟩
      obtain ⟨B, hB, rfl⟩ := Finset.mem_image.mp hA
      exact ⟨B, hB, (mem_reindexRegion _ _ _).mp (B.reindex_finsetCells e ▸ hU)⟩
    · rintro ⟨B, hB, hU⟩
      exact ⟨B.reindex e, Finset.mem_image_of_mem _ hB,
        (B.reindex_finsetCells e).symm ▸ (mem_reindexRegion _ _ _).mpr hU⟩

@[simp] theorem reindexPalette_symm_reindex (e : Fin m ≃ Fin n) (P : Finset (Box n)) :
    reindexPalette e.symm (reindexPalette e P) = P := by
  unfold reindexPalette
  rw [Finset.map_map]
  have h : (reindexBoxEmbedding e).trans (reindexBoxEmbedding e.symm) = Function.Embedding.refl (Box n) := by
    ext R i
    simp [reindexBoxEmbedding, reindexBox]
  rw [h, Finset.map_refl]

@[simp] theorem reindexRegion_symm_reindex (e : Fin m ≃ Fin n) (U : Finset (Site n)) :
    reindexRegion e.symm (reindexRegion e U) = U := by
  ext u
  simp only [mem_reindexRegion]
  have h : (reindexSite e).symm ((reindexSite e.symm).symm u) = u := by
    funext i
    simp
  rw [h]

theorem finiteRegionTiling_reindex_iff {P : Finset (Box n)} {U : Finset (Site n)} (e : Fin m ≃ Fin n) :
    FiniteRegionTiling (reindexPalette e P) (reindexRegion e U) ↔ FiniteRegionTiling P U := by
  constructor
  · intro h
    simpa only [reindexPalette_symm_reindex, reindexRegion_symm_reindex] using h.reindex e.symm
  · exact fun h => h.reindex e

end ContinuousRectangleTilings

