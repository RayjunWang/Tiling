import Theorems.RectangleTilingsSpacedPeriodicEnclosures
import Theorems.RectangleTilingsWideCapCoreCover
import Theorems.RectangleTilingsRetainedEnclosureAtlas
import Theorems.RectangleTilingsIndependentFarOutletSplit
import Theorems.RectangleTilingsAuxiliaryPrimitiveBoundary

/-! The actual spaced enclosure endpoints give an exact wide core cover
whose primitive count can be selected before transverse enlargement. -/

set_option autoImplicit false
set_option maxHeartbeats 6400000
noncomputable section

namespace ContinuousRectangleTilings

open ProjectedArray ProjectedRodExterior
open scoped Classical

theorem SpacedPeriodicEnclosureRoster.exists_fatCoreChart
    {ι : Type} {I : Finset ι} {B : HalfOpenLatticeBox 3} {X : ι → HalfOpenLatticeBox 3}
    {fixed : Fin 3 → Finset ℤ} {M margin spacing budget : ℕ}
    (R : SpacedPeriodicEnclosureRoster I B X fixed M margin spacing budget)
    (hFaces : ∀ j, B.lower j ∈ fixed j ∧ B.upper j ∈ fixed j)
    (hB : ∀ j, B.lower j < B.upper j)
    (hPos : ∀ p ∈ I, ∀ j, (X p).lower j < (X p).upper j)
    (hSpan : ∀ p ∈ I, NonspanningTwo B (R.outer p))
    (hPair : (I : Set ι).Pairwise fun p q => (R.outer p).SeparatedBy (R.outer q) 1)
    (fat : ℕ) (hFat : fat ≤ spacing) :
    ∃ A : ExteriorFatChart fat (cohortCommonExterior B I R.outer),
      A.count ≤ (budget * budget) ^ 3 ∧ ∀ p, UsesCuts R.levels (A.cell p) := by
  have hBroad (p : ι) (hp : p ∈ I) (j : Fin 3) : (R.outer p).lower j < (R.outer p).upper j :=
    ((R.enclosed p hp).1 j).1.trans_lt ((hPos p hp j).trans_le ((R.enclosed p hp).1 j).2.2)
  have hN (p : ι) (hp : p ∈ I) := (R.enclosed p hp).2
  have hNonempty : (cohortCommonExterior B I R.outer).Nonempty := by
    by_cases empty : I = ∅
    · refine ⟨B.lower, ?_⟩
      simpa only [cohortCommonExterior, empty, Finset.biUnion_empty, Finset.sdiff_empty] using
        (B.mem_finsetCells_iff _).mpr (fun j => ⟨le_rfl, hB j⟩)
    · obtain ⟨p, hp⟩ := Finset.nonempty_iff_ne_empty.mpr empty
      obtain ⟨j, _, _, hSide, _⟩ := hSpan p hp
      rcases hSide with hLower | hUpper
      · exact ⟨_, enclosureFaceNeighborSite_mem_exterior B I R.outer p hp (R.outer p) rfl j true
          (hN p hp) (hBroad p hp) hLower (fun q hq hn => hPair hp hq hn.symm)⟩
      · exact ⟨_, enclosureFaceNeighborSite_mem_exterior B I R.outer p hp (R.outer p) rfl j false
          (hN p hp) (hBroad p hp) hUpper (fun q hq hn => hPair hp hq hn.symm)⟩
  obtain ⟨n, cell, root, hCount, hCover, hDisj, hWidth, hGrid, hPath⟩ :=
    exists_fatCohortCommonExterior_grid_with_grid R.levels B I R.outer budget fat R.level_count
      (fun j => ⟨R.keep_fixed j (hFaces j).1, R.keep_fixed j (hFaces j).2⟩) R.endpoints
      (fun j x y hx hy hxy => (Int.ofNat_le.mpr hFat).trans (R.spaced j x hx y hy hxy))
      (connected_exterior I B R.outer hN hBroad hSpan hPair) hNonempty
  exact ⟨⟨n, cell, root, hCover, hDisj, hWidth, hPath⟩, hCount, fun p j => ⟨(hGrid p j).1, (hGrid p j).2.1⟩⟩

theorem exists_uniform_wideCapCoreFromEnclosureRoster_with_cut_gaps (M : ℕ+) (budget : ℕ) :
    ∃ fat limit : ℕ, 0 < fat ∧
    ∀ {ι : Type} {I : Finset ι} {B : HalfOpenLatticeBox 3} {X : ι → HalfOpenLatticeBox 3}
      {fixed : Fin 3 → Finset ℤ} {margin spacing : ℕ},
    ∀ (R : SpacedPeriodicEnclosureRoster I B X fixed M margin spacing budget)
      (late : ℕ) (stride : ℤ),
    1 ≤ stride → (late : ℤ) ≤ stride → (M : ℤ) ∣ stride - 1 →
    stride * ((fat : ℤ) + (M : ℤ)) ≤ (spacing : ℤ) →
    (∀ j, B.lower j ∈ fixed j ∧ B.upper j ∈ fixed j) →
    (∀ j, B.lower j < B.upper j) →
    (∀ p ∈ I, ∀ j, (X p).lower j < (X p).upper j) →
    (∀ p ∈ I, NonspanningTwo B (R.outer p)) →
    (I : Set ι).Pairwise (fun p q => (R.outer p).SeparatedBy (R.outer q) 1) →
    finiteRegionCharge (periodPalette M) (cohortCommonExterior B I R.outer) = 0 →
    ∃ H : AuxiliaryBasePrimitiveCover M late limit (cohortCommonExterior B I R.outer),
      (∀ p j, (late : ℤ) ≤ (H.box p).upper j - (H.box p).lower j) ∧
      ∀ p j x, x ∈ R.levels j →
        ((H.box p).lower j = x ∨ (late : ℤ) ≤ |(H.box p).lower j - x|) ∧
        ((H.box p).upper j = x ∨ (late : ℤ) ≤ |(H.box p).upper j - x|) := by
  obtain ⟨fat, limit, hFat, build⟩ := exists_uniform_wideCapCoreCover_with_cut_gaps M ((budget * budget) ^ 3) budget
  refine ⟨fat, limit, hFat, ?_⟩
  intro ι I B X fixed margin spacing R late stride hStride hLate hM hSpace hFaces hB hPos hSpan hPair hZero
  have hSpacing : fat ≤ spacing := by
    have hNonneg : 0 ≤ (fat : ℤ) + (M : ℤ) := by positivity
    have hMul := mul_le_mul_of_nonneg_right hStride hNonneg
    rw [one_mul] at hMul
    have hm : (0 : ℤ) ≤ M := Int.natCast_nonneg _
    exact Int.ofNat_le.mp (by omega)
  obtain ⟨A, hCount, hCuts⟩ := R.exists_fatCoreChart hFaces hB hPos hSpan hPair fat hSpacing
  exact build A R.levels late stride hCount hStride hLate hM
    (fun j => ⟨⟨B.lower j, R.keep_fixed j (hFaces j).1⟩, R.level_count j⟩)
    (fun j x hx y hy hxy => hSpace.trans (R.spaced j x hx y hy hxy)) hCuts hZero

theorem exists_uniform_wideCapCoreFromEnclosureRoster (M : ℕ+) (budget : ℕ) :
    ∃ fat limit : ℕ, 0 < fat ∧
    ∀ {ι : Type} {I : Finset ι} {B : HalfOpenLatticeBox 3} {X : ι → HalfOpenLatticeBox 3}
      {fixed : Fin 3 → Finset ℤ} {margin spacing : ℕ},
    ∀ (R : SpacedPeriodicEnclosureRoster I B X fixed M margin spacing budget)
      (late : ℕ) (stride : ℤ),
    1 ≤ stride → (late : ℤ) ≤ stride → (M : ℤ) ∣ stride - 1 →
    stride * ((fat : ℤ) + (M : ℤ)) ≤ (spacing : ℤ) →
    (∀ j, B.lower j ∈ fixed j ∧ B.upper j ∈ fixed j) →
    (∀ j, B.lower j < B.upper j) →
    (∀ p ∈ I, ∀ j, (X p).lower j < (X p).upper j) →
    (∀ p ∈ I, NonspanningTwo B (R.outer p)) →
    (I : Set ι).Pairwise (fun p q => (R.outer p).SeparatedBy (R.outer q) 1) →
    finiteRegionCharge (periodPalette M) (cohortCommonExterior B I R.outer) = 0 →
    ∃ H : AuxiliaryBasePrimitiveCover M late limit (cohortCommonExterior B I R.outer),
      ∀ p j, (late : ℤ) ≤ (H.box p).upper j - (H.box p).lower j := by
  obtain ⟨fat, limit, hFat, build⟩ := exists_uniform_wideCapCoreFromEnclosureRoster_with_cut_gaps M budget
  refine ⟨fat, limit, hFat, ?_⟩
  intro ι I B X fixed margin spacing R late stride hStride hLate hPer hSpace hFaces hB hPos hSpan hPair hCharge
  obtain ⟨H, hWidth, _⟩ := build R late stride hStride hLate hPer hSpace hFaces hB hPos hSpan hPair hCharge
  exact ⟨H, hWidth⟩
theorem AuxiliaryBasePrimitiveCover.normalWallMargins_of_cut_gaps
    {M late limit : ℕ} {V : Finset (Site 3)}
    (H : AuxiliaryBasePrimitiveCover M late limit V)
    (B : HalfOpenLatticeBox 3) (levels : Fin 3 → Finset ℤ) (hLate : 0 < late) (hV : V ⊆ B.finsetCells)
    (hWidth : ∀ p j, (late : ℤ) ≤ (H.box p).upper j - (H.box p).lower j)
    (hFaces : ∀ j, B.lower j ∈ levels j ∧ B.upper j ∈ levels j)
    (hCut : ∀ p j x, x ∈ levels j →
      ((H.box p).lower j = x ∨ (late : ℤ) ≤ |(H.box p).lower j - x|) ∧
      ((H.box p).upper j = x ∨ (late : ℤ) ≤ |(H.box p).upper j - x|)) :
    ∀ p j, (H.box p).NormalWallMargins B j late := by
  intro p j
  have hp : (H.box p).finsetCells ⊆ V := by
    have hp' := Finset.subset_biUnion_of_mem (fun q => (H.box q).finsetCells) (Finset.mem_univ p)
    exact hp'.trans (le_of_eq H.cover)
  have hn := HalfOpenLatticeBox.isNestedIn_of_positive_cells_subset
    (fun k => sub_pos.mp ((Int.ofNat_lt.mpr hLate).trans_le (hWidth p k))) (hp.trans hV)
  have hLo := (hCut p j _ (hFaces j).1).1
  have hHi := (hCut p j _ (hFaces j).2).2
  rw [abs_of_nonneg (sub_nonneg.mpr (hn j).1)] at hLo
  rw [abs_of_nonpos (sub_nonpos.mpr (hn j).2.2)] at hHi
  exact ⟨hLo, hHi.imp_right (fun h => by omega)⟩


/-- Keep the wide transverse dimensions while making every core source
strictly nonspanning in its normal direction. Each primitive contributes
at most two keys to the late roster. -/
theorem AuxiliaryBasePrimitiveCover.exists_wideCapNormalSplit
    {M late limit : ℕ} {V : Finset (Site 3)}
    (H : AuxiliaryBasePrimitiveCover M late limit V)
    (B : HalfOpenLatticeBox 3) (minimum wall far : ℕ)
    (hM : 0 < M) (hLate : 0 < late) (hMinimum : 0 < minimum) (hFar : 0 < far)
    (hWidth : ∀ p j, (late : ℤ) ≤ (H.box p).upper j - (H.box p).lower j)
    (hMinimumWide : minimum ≤ late) (hWallWide : wall ≤ late)
    (hWalls : ∀ p j, (H.box p).NormalWallMargins B j late) (hV : V ⊆ B.finsetCells)
    (hRoom : ∀ j, 2 * (far : ℤ) + 2 * ((max (max minimum wall) far : ℕ) : ℤ) +
      (M : ℤ) ≤ B.upper j - B.lower j) :
    ∃ H' : AuxiliaryBasePrimitiveCover M late (2 * limit) V,
      (∀ p j, j ≠ H'.normal p → (late : ℤ) ≤ (H'.box p).upper j - (H'.box p).lower j) ∧
      (∀ p, (H'.box p).NormalWallMargins B (H'.normal p) wall) ∧
      (∀ p, let j := H'.normal p
        (minimum : ℤ) ≤ (H'.box p).upper j - (H'.box p).lower j ∧
        ((far : ℤ) ≤ (H'.box p).lower j - B.lower j ∨ (far : ℤ) ≤ B.upper j - (H'.box p).upper j)) := by
  have hWall (p : Fin H.count) : (H.box p).NormalWallMargins B (H.normal p) wall :=
    ⟨(hWalls p _).1.imp_right ((Int.ofNat_le.mpr hWallWide).trans ·),
     (hWalls p _).2.imp_right ((Int.ofNat_le.mpr hWallWide).trans ·)⟩
  obtain ⟨D, origin, _, hDWall, hDMinimum, hDFar⟩ :=
    H.exists_wallSplit_with_indexed_minimum_splitMargins (wall := wall) (far := far)
      B (fun _ => minimum) hM hLate (fun _ => hMinimum) hFar
      (fun p => (Int.ofNat_le.mpr hMinimumWide).trans (hWidth p (H.normal p))) hV
      (fun p => hRoom (H.normal p)) hWall
  exact ⟨D, (fun p j hj => (D.geometry p).transverseFat j hj), hDWall,
    fun p => ⟨hDMinimum p, hDFar p⟩⟩

end ContinuousRectangleTilings

