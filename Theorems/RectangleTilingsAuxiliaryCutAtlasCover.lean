import Theorems.RectangleTilingsCompressExteriorCharts

/-! Bounded auxiliary primitive readback for a common heterogeneous cut atlas. -/
set_option autoImplicit false
set_option maxHeartbeats 1700000
noncomputable section

namespace ContinuousRectangleTilings

def compressedCutAtlasCube (period : ℕ+) (keep levels : ℕ) : HalfOpenLatticeBox 3 :=
  ⟨0, fun _ => (period : ℤ) + (levels : ℤ) * ((keep : ℤ) + (period : ℤ))⟩

theorem compressCutBox_subset_atlasCube {S : Fin 3 → Finset ℤ} {period : ℕ+} {keep : ℕ}
    (C : ∀ j, FiniteCutCompression (S j) period keep) (B : HalfOpenLatticeBox 3)
    (hCuts : UsesCuts S B) (bound : ℕ) (hN : ∀ j, (S j).card ≤ bound) :
    (compressCutBox C B).finsetCells ⊆ (compressedCutAtlasCube period keep bound).finsetCells := by
  intro x hx
  apply (HalfOpenLatticeBox.mem_finsetCells_iff _ _).mpr
  intro j
  have hh := ((compressCutBox C B).mem_finsetCells_iff x).mp hx j
  have hL := (C j).bounded _ (hCuts j).1
  have hU := (C j).bounded _ (hCuts j).2
  have hBound := mul_le_mul_of_nonneg_right (Int.ofNat_le.mpr (hN j))
    (by positivity : (0 : ℤ) ≤ (keep : ℤ) + (period : ℤ))
  refine ⟨hL.1.trans hh.1, hh.2.trans_le (hU.2.trans ?_)⟩
  exact add_le_add le_rfl hBound

/-- The count of positive upper primitives is bounded using the
compressed atlas volume. Stretching replaces each actual tile by its
one physical primitive and restores its original literal support. -/
theorem exists_auxiliaryPrimitiveCover_of_compressedTiling
    (M c d period : ℕ+) {S : Fin 3 → Finset ℤ} {keep bound : ℕ}
    (C : ∀ j, FiniteCutCompression (S j) period keep) (width : ℕ)
    (hc : width ≤ c) (hd : width ≤ d) (hM : (M : ℕ) ∣ (period : ℕ))
    (U : Finset (Site 3))
    (hInside : U ⊆ (compressedCutAtlasCube period keep bound).finsetCells)
    (hTiling : FiniteRegionTiling (auxiliaryBarPalette M c d) U) :
    Nonempty (AuxiliaryBasePrimitiveCover M width
      (compressedCutAtlasCube period keep bound).finsetCells.card (stretchRegion (fun j => (C j).stretch) U)) := by
  obtain ⟨tiles, hTiles, hCover⟩ := hTiling
  let cap := (compressedCutAtlasCube period keep bound).finsetCells.card
  let φ := fun j => (C j).stretch
  have hMax : tiles.card ≤ cap := finiteTileCount_le_regionCard tiles hTiles (hCover.symm ▸ hInside)
  exact ⟨(AuxiliaryBasePrimitiveCover.stretchAuxiliaryTiles M c d width cap period hc hd hM φ
      (fun j => (C j).mono) (fun j => (C j).admissible) tiles hMax hTiles).castRegion (congrArg _ hCover)⟩

end ContinuousRectangleTilings
