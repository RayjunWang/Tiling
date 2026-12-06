import Theorems.RectangleTilingsArrayCharge

/-!
# Physical array footprints and joining prisms

The rectangular footprint is a grid of one projected original type.
Its exact period-base charge is unchanged by a thickening congruent to
one, and the literal joining and height-update prisms use the same
original tile type.
-/

set_option autoImplicit false

namespace ContinuousRectangleTilings.ProjectedArray

open scoped BigOperators

variable {P : Finset (Box 4)}

def arrayFootprint (i : Fin 4) (a : Atom P) (scale : ℕ) : HalfOpenLatticeBox 3 :=
  runGeometryBox a.anchor (fun j => scale * (deleteAxisBox i a.tile.val j : ℕ))

theorem arrayFootprint_width (i : Fin 4) (a : Atom P) (scale : ℕ) (j : Fin 3) :
    (arrayFootprint i a scale).upper j - (arrayFootprint i a scale).lower j =
      ((scale * (deleteAxisBox i a.tile.val j : ℕ) : ℕ) : ℤ) := by
  simp [arrayFootprint, runGeometryBox]

theorem arrayFootprint_ordered (i : Fin 4) (a : Atom P) (scale : ℕ) (j : Fin 3) :
    (arrayFootprint i a scale).lower j ≤ (arrayFootprint i a scale).upper j :=
  sub_nonneg.mp ((arrayFootprint_width i a scale j).symm ▸ Int.natCast_nonneg _)

/-- All physical footprints tile by their projected original rectangle. -/
theorem arrayFootprint_positive (i : Fin 4) (a : Atom P) (scale : ℕ) :
    FiniteRegionTiling (deleteAxisPalette P i) (arrayFootprint i a scale).finsetCells := by
  let R : ↥(deleteAxisPalette P i) :=
    ⟨deleteAxisBox i a.tile.val, Finset.mem_image.mpr ⟨a.tile.val, a.tile.property, rfl⟩⟩
  have hdiv (j : Fin 3) : (R.val j : ℤ) ∣ (arrayFootprint i a scale).upper j -
      (arrayFootprint i a scale).lower j := by
    rw [arrayFootprint_width]
    exact_mod_cast dvd_mul_left (deleteAxisBox i a.tile.val j : ℕ) scale
  obtain ⟨T, _, hd, hc⟩ := exists_multipleGridTiling (arrayFootprint i a scale) R
    (arrayFootprint_ordered i a scale) hdiv
  exact ⟨T, hd, hc⟩

/-- Thickening with unit residue preserves the exact E-value at its literal
transverse anchor. -/
theorem arrayFootprint_charge (M : ℕ+) (i : Fin 4) (a : Atom P) (scale : ℕ)
    (hscale : Nat.ModEq (M : ℕ) scale 1) :
    finiteRegionCharge (periodPalette M) (arrayFootprint i a scale).finsetCells =
      footprintCharge M i a := by
  have ht := finiteRegionCharge_runGeometryBox (periodPalette M) a.anchor
    (fun j => scale * (deleteAxisBox i a.tile.val j : ℕ))
  change finiteRegionCharge (periodPalette M) (arrayFootprint i a scale).finsetCells = _ at ht
  rw [ht, footprintCharge, faceChargeMonomial]
  congr 1
  simp only [rectangleCharge_eq_prod]
  apply Finset.prod_congr rfl
  intro j _
  exact geometricFactor_eq_of_modEq_of_zero
    (chargeCoordinate (periodPalette M) j : Base M) (M : ℕ) _ _
    (geometricFactor_period_eq_zero M j) (by
      simpa only [one_mul] using hscale.mul (Nat.ModEq.refl (deleteAxisBox i a.tile.val j : ℕ)))

/-- These prisms use the actual original type recorded in the atom. -/
theorem exists_arrayPrism_original_grid (i : Fin 4) (a : Atom P) (scale : ℕ)
    (start : ℤ) (L : ℕ) (hL : (a.tile.val i : ℕ) ∣ L) :
    ∃ T : Finset (AnchoredBox P), (∀ t ∈ T, t.tile = a.tile) ∧
      (T : Set (AnchoredBox P)).PairwiseDisjoint AnchoredBox.finsetCells ∧
      T.biUnion AnchoredBox.finsetCells = (extrudedBox i start L (arrayFootprint i a scale)).finsetCells := by
  let B := extrudedBox i start L (arrayFootprint i a scale)
  apply exists_multipleGridTiling B a.tile (extrudedBox_ordered i start L _
    (arrayFootprint_ordered i a scale))
  intro k
  obtain he | ⟨j, he⟩ := Fin.eq_self_or_eq_succAbove i k
  · subst k
    have hd : (a.tile.val i : ℤ) ∣ (L : ℤ) := by exact_mod_cast hL
    simpa [B] using hd
  · subst k
    change (a.tile.val (i.succAbove j) : ℤ) ∣
      (extrudedBox i start L (arrayFootprint i a scale)).upper (i.succAbove j) -
        (extrudedBox i start L (arrayFootprint i a scale)).lower (i.succAbove j)
    rw [extrudedBox_transverse_upper, extrudedBox_transverse_lower, arrayFootprint_width]
    exact_mod_cast dvd_mul_left (a.tile.val (i.succAbove j) : ℕ) scale

theorem arrayPeriodicJoin_positive (M : ℕ) (i : Fin 4) (a : Atom P) (scale : ℕ)
    (start : ℤ) (L : ℕ) (hMi : (a.tile.val i : ℕ) ∣ M) (hL : M ∣ L) :
    FiniteRegionTiling P (extrudedBox i start L (arrayFootprint i a scale)).finsetCells := by
  obtain ⟨T, _, hd, hc⟩ := exists_arrayPrism_original_grid i a scale start L (hMi.trans hL)
  exact ⟨T, hd, hc⟩

/-- The difference between the old and updated prefixes is the literal
prism of height one original normal side. -/
theorem arrayHeightUpdate_difference_eq (i : Fin 4) (a : Atom P) (scale : ℕ) (start : ℤ) :
    (extrudedBox i start (heightUpdate i a).height (arrayFootprint i (heightUpdate i a) scale)).finsetCells \
        (extrudedBox i start a.height (arrayFootprint i a scale)).finsetCells =
      (extrudedBox i (start + (a.height : ℤ)) (a.tile.val i : ℕ) (arrayFootprint i a scale)).finsetCells := by
  classical
  have hB : arrayFootprint i (heightUpdate i a) scale = arrayFootprint i a scale := rfl
  rw [hB]
  ext u
  simp only [← extrudedRegion_box, Finset.mem_sdiff, mem_extrudedRegion, heightUpdate, Nat.cast_add,
    add_assoc]
  constructor
  · rintro ⟨⟨hlo, hhi, hbase⟩, hnot⟩
    refine ⟨?_, hhi, hbase⟩
    by_contra! hlt
    exact hnot ⟨hlo, hlt, hbase⟩
  · rintro ⟨hlo, hhi, hbase⟩
    exact ⟨⟨by omega, hhi, hbase⟩, fun hu => (not_lt_of_ge hlo) hu.2.1⟩

theorem arrayHeightUpdate_difference_positive (i : Fin 4) (a : Atom P) (scale : ℕ)
    (start : ℤ) :
    FiniteRegionTiling P
      ((extrudedBox i start (heightUpdate i a).height (arrayFootprint i (heightUpdate i a) scale)).finsetCells \
        (extrudedBox i start a.height (arrayFootprint i a scale)).finsetCells) := by
  rw [arrayHeightUpdate_difference_eq]
  obtain ⟨T, _, hd, hc⟩ := exists_arrayPrism_original_grid i a scale
    (start + (a.height : ℤ)) (a.tile.val i : ℕ) (dvd_refl _)
  exact ⟨T, hd, hc⟩

end ContinuousRectangleTilings.ProjectedArray

