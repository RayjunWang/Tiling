import Theorems.RectangleTilingsThickAuxiliaryPalette
import Theorems.RectangleTilingsCohortStretchCover

/-! Preserve thickness on all axes when reading back a compressed auxiliary tiling. -/

set_option autoImplicit false
set_option maxHeartbeats 2400000
noncomputable section

namespace ContinuousRectangleTilings

private theorem strictMono_int_interval_ge (f : ℤ → ℤ) (hf : StrictMono f)
    {a b : ℤ} (hab : a ≤ b) : b - a ≤ f b - f a := by
  apply Int.leInduction (m := a) (motive := fun u _ => u - a ≤ f u - f a) ?_ ?_ b hab
  · simp
  · intro u _ ih
    have hs := hf (show u < u + 1 by omega)
    omega

private theorem latticeBounds_finsetCells_eq {d : ℕ} {P : Finset (Box d)} (A : AnchoredBox P) :
    A.latticeBounds.finsetCells = A.finsetCells := by
  ext u
  rw [HalfOpenLatticeBox.mem_finsetCells_iff, AnchoredBox.mem_finsetCells_iff, A.latticeBounds_cells]

theorem exists_fat_auxiliaryPrimitiveCover_of_stretch {Q : Finset (Box 3)}
    (M : ℕ+) (width bound period : ℕ)
    (hM : (M : ℕ) ∣ period)
    (hShape : ∀ R ∈ Q, ∃ n : Fin 3, (M : ℕ) ∣ (R n : ℕ))
    (hWidth : ∀ R ∈ Q, ∀ j, width ≤ (R j : ℕ))
    (φ : Fin 3 → ℤ → ℤ) (hφ : ∀ j, StrictMono (φ j))
    (hPhase : ∀ j, AdmissibleChargeMesh period (φ j))
    (tiles : Finset (AnchoredBox Q)) (hBound : tiles.card ≤ bound)
    (hDisj : (tiles : Set (AnchoredBox Q)).PairwiseDisjoint AnchoredBox.finsetCells) :
    ∃ C : AuxiliaryBasePrimitiveCover M width bound (stretchRegion φ (tiles.biUnion AnchoredBox.finsetCells)),
      ∀ p j, (width : ℤ) ≤ (C.box p).upper j - (C.box p).lower j := by
  classical
  have hs (A : ↥tiles) := hShape A.val.tile.val A.val.tile.property
  choose normal hNorm using hs
  let B (A : ↥tiles) := stretchedLatticeBox φ A.val.latticeBounds
  have hW (A : ↥tiles) (j : Fin 3) :
      ((A.val.tile.val j : ℕ) : ℤ) ≤ (B A).upper j - (B A).lower j := by
    have hOrd : A.val.latticeBounds.lower j ≤ A.val.latticeBounds.upper j := by
      change A.val.anchor j ≤ A.val.anchor j + (A.val.tile.val j : ℕ)
      have h := Int.natCast_nonneg (A.val.tile.val j : ℕ)
      omega
    have he := strictMono_int_interval_ge (φ j) (hφ j) hOrd
    change A.val.anchor j + (A.val.tile.val j : ℕ) - A.val.anchor j ≤ (B A).upper j - (B A).lower j at he
    omega
  have hCells (A : ↥tiles) : (B A).finsetCells = stretchRegion φ A.val.finsetCells := by
    change (stretchedLatticeBox φ A.val.latticeBounds).finsetCells = _
    rw [← stretchRegion_box φ hφ, latticeBounds_finsetCells_eq]
  have hFat (A : ↥tiles) (j : Fin 3) : (width : ℤ) ≤ (B A).upper j - (B A).lower j :=
    (Int.ofNat_le.mpr (hWidth _ A.val.tile.property j)).trans (hW A j)
  have hGeo (A : ↥tiles) : AuxiliaryPeriodicPrimitive M width (B A) (normal A) := by
    refine ⟨sub_pos.mp (lt_of_lt_of_le (Int.ofNat_lt.mpr (A.val.tile.val (normal A)).pos) (hW A _)), ?_,
      fun j _ => hFat A j⟩
    apply (hPhase (normal A)).dvd_interval (M : ℤ) _ _ (Int.natCast_dvd_natCast.mpr hM)
    change (M : ℤ) ∣ A.val.anchor (normal A) + (A.val.tile.val (normal A) : ℕ) - A.val.anchor (normal A)
    rw [add_sub_cancel_left]
    exact Int.natCast_dvd_natCast.mpr (hNorm A)
  have hApart : Pairwise fun A A' : ↥tiles => Disjoint (B A).finsetCells (B A').finsetCells := by
    intro A A' hne
    rw [hCells, hCells]
    exact wireGridLiftCells_disjoint φ hφ
      (hDisj A.property A'.property (fun h => hne (Subtype.ext h)))
  have hCover : (Finset.univ : Finset ↥tiles).biUnion (fun A => (B A).finsetCells) =
      stretchRegion φ (tiles.biUnion AnchoredBox.finsetCells) := by
    rw [stretchRegion_biUnion]
    ext u
    simp only [hCells, Finset.mem_biUnion, Finset.mem_univ, true_and]
    exact ⟨fun ⟨A, h⟩ => ⟨A.val, A.property, h⟩, fun ⟨A, hA, hu⟩ => ⟨⟨A, hA⟩, hu⟩⟩
  refine ⟨AuxiliaryBasePrimitiveCover.ofIndexed B normal (by simpa using hBound) hGeo hApart hCover, ?_⟩
  intro p j
  exact hFat _ j

end ContinuousRectangleTilings
