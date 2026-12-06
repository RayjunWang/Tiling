import Theorems.RectangleTilingsSpacedPeriodicEnclosures
import Theorems.RectangleTilingsCapCollarAssembly

/-! The phase-preserving outer cut roster deletes only neutral projected
shells. Its core therefore has exactly the remaining period charge. -/
set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

open ProjectedArray

namespace SpacedPeriodicEnclosureRoster

variable {ι : Type} {I : Finset ι} {M : ℕ+}
  {B : HalfOpenLatticeBox 3} {X : ι → HalfOpenLatticeBox 3}
  {fixed : Fin 3 → Finset ℤ} {margin spacing budget : ℕ}
  (R : SpacedPeriodicEnclosureRoster I B X fixed M margin spacing budget)

theorem charge_eq_inner (p : ι) (hp : p ∈ I) :
    finiteRegionCharge (periodPalette M) (R.outer p).finsetCells =
      finiteRegionCharge (periodPalette M) (X p).finsetCells := by
  have hL (j : Fin 3) : (R.outer p).lower j ≡ (X p).lower j [ZMOD (M : ℤ)] := by
    rcases R.lower_pad p hp j with ⟨h, hh⟩ | ⟨_, hd⟩
    · rw [h, hh]
    · exact Int.modEq_iff_dvd.mpr hd
  have hU (j : Fin 3) : (R.outer p).upper j ≡ (X p).upper j [ZMOD (M : ℤ)] := by
    rcases R.upper_pad p hp j with ⟨h, hh⟩ | ⟨_, hd⟩
    · rw [h, hh]
    · exact (Int.modEq_iff_dvd.mpr hd).symm
  have hInner (j : Fin 3) : (X p).lower j ≤ (X p).upper j := ((R.enclosed p hp).1 j).2.1
  have hOuter (j : Fin 3) : (R.outer p).lower j ≤ (R.outer p).upper j := ((R.enclosed p hp).2 j).2.1
  have hWidths (j : Fin 3) :
      Nat.ModEq (M : ℕ) (latticeBoxSideLengths (R.outer p) j) (latticeBoxSideLengths (X p) j) := by
    apply Int.natCast_modEq_iff.mp
    change (((R.outer p).upper j - (R.outer p).lower j).toNat : ℤ) ≡
      (((X p).upper j - (X p).lower j).toNat : ℤ) [ZMOD (M : ℤ)]
    rw [Int.toNat_of_nonneg (sub_nonneg.mpr (hOuter j)), Int.toNat_of_nonneg (sub_nonneg.mpr (hInner j))]
    exact (hU j).sub (hL j)
  have hEq := (periodPalette_twoAxisCondition M).finiteRegionCharge_eq_of_box_modEq_three (M : ℕ)
    (periodPalette_side_dvd M) (R.outer p).lower (X p).lower
    (latticeBoxSideLengths (R.outer p)) (latticeBoxSideLengths (X p)) hL hWidths
  rwa [runGeometryBox_sideLengths_eq _ hOuter, runGeometryBox_sideLengths_eq _ hInner] at hEq

theorem neutral_shell (p : ι) (hp : p ∈ I) :
    finiteRegionCharge (periodPalette M) ((R.outer p).finsetCells \ (X p).finsetCells) = 0 := by
  rw [finiteRegionCharge_sdiff_of_subset _ _ _ (R.enclosed p hp).1.finsetCells_subset, R.charge_eq_inner p hp, sub_self]

theorem core_period_zero
    (hApart : (I : Set ι).PairwiseDisjoint fun p => (R.outer p).finsetCells)
    (hZero : finiteRegionCharge (periodPalette M) (B.finsetCells \ I.biUnion (fun p => (X p).finsetCells)) = 0) :
    finiteRegionCharge (periodPalette M) (B.finsetCells \ I.biUnion (fun p => (R.outer p).finsetCells)) = 0 := by
  exact cap_core_projected_zero_of_neutral_collars (periodPalette_twoAxisCondition M) M (periodPalette_side_dvd M)
    I B.finsetCells (fun p => (R.outer p).finsetCells) (fun p => (X p).finsetCells)
    (fun p hp => (R.enclosed p hp).1.finsetCells_subset) (fun p hp => (R.enclosed p hp).2.finsetCells_subset)
    hApart R.neutral_shell hZero


theorem outer_separation_of_positive (p q : ι) (hp : p ∈ I) (hq : q ∈ I)
    (h : (R.outer p).SeparatedBy (R.outer q) 1) :
    (R.outer p).SeparatedBy (R.outer q) (spacing : ℤ) := by
  obtain ⟨j, hj | hj⟩ := h
  · exact ⟨j, Or.inl (by
      have hgap := R.spaced j ((R.outer p).upper j) (R.endpoints p hp j).2
        ((R.outer q).lower j) (R.endpoints q hq j).1 (by omega)
      omega)⟩
  · exact ⟨j, Or.inr (by
      have hgap := R.spaced j ((R.outer q).upper j) (R.endpoints q hq j).2
        ((R.outer p).lower j) (R.endpoints p hp j).1 (by omega)
      omega)⟩

end SpacedPeriodicEnclosureRoster
end ContinuousRectangleTilings
