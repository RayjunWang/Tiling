import Theorems.RectangleTilingsTwoOriginBoxEnclosures
import Theorems.RectangleTilingsCohortCommonExterior

/-! Exact endpoint-grid partition of a planar cap face. -/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

open HalfOpenLatticeBox

theorem exists_boxExteriorGridCover {d : ℕ} {ι : Type*} (B : HalfOpenLatticeBox d)
    (I : Finset ι) (O : ι → HalfOpenLatticeBox d) (levels : Fin d → Finset ℤ) (N fat : ℕ)
    (hCount : ∀ j, (levels j).card ≤ N)
    (hB : ∀ j, B.lower j ∈ levels j ∧ B.upper j ∈ levels j)
    (hO : ∀ p ∈ I, ∀ j, (O p).lower j ∈ levels j ∧ (O p).upper j ∈ levels j)
    (hGap : ∀ j a b, a ∈ levels j → b ∈ levels j → a < b → (fat : ℤ) ≤ b - a) :
    ∃ J : Finset (HalfOpenLatticeBox d),
      J.card ≤ (N * N) ^ d ∧
      (J.biUnion HalfOpenLatticeBox.finsetCells) = B.finsetCells \ I.biUnion (fun p => (O p).finsetCells) ∧
      ((J : Set (HalfOpenLatticeBox d)).PairwiseDisjoint HalfOpenLatticeBox.finsetCells) ∧
      (∀ C ∈ J, C.IsGridCell levels ∧ ∀ j, (fat : ℤ) ≤ C.upper j - C.lower j) := by
  classical
  let U := B.finsetCells \ I.biUnion (fun p => (O p).finsetCells)
  let J := (latticeGridBoxes levels).filter fun C => C.lower ∈ U
  have hCell (C : HalfOpenLatticeBox d) (hC : C ∈ J) : C.IsGridCell levels :=
    mem_latticeGridBoxes.mp (Finset.mem_filter.mp hC).1
  have hInside {C : HalfOpenLatticeBox d} (hC : C.IsGridCell levels) {u v : Site d}
      (hu : u ∈ C.cells) (hv : v ∈ C.cells) : u ∈ U ↔ v ∈ U := by
    have hRead (A : HalfOpenLatticeBox d) (hA : ∀ j, A.lower j ∈ levels j ∧ A.upper j ∈ levels j) :
        u ∈ A.finsetCells ↔ v ∈ A.finsetCells := by
      rw [A.mem_finsetCells_iff, A.mem_finsetCells_iff]
      exact hC.mem_box_iff hA hu hv
    simp only [U, Finset.mem_sdiff, Finset.mem_biUnion, hRead B hB]
    exact and_congr_right (fun _ => not_congr (exists_congr (fun p =>
      and_congr_right (fun hp => hRead (O p) (hO p hp)))))
  have hRoot {C : HalfOpenLatticeBox d} (hC : C.IsGridCell levels) : C.lower ∈ C.cells :=
    fun j => ⟨le_rfl, (hC j).2.2.1⟩
  refine ⟨J, (Finset.card_filter_le _ _).trans (latticeGridBoxes_card_le levels N hCount), ?_, ?_, ?_⟩
  · ext u
    constructor
    · intro hu
      obtain ⟨C, hC, hU⟩ := Finset.mem_biUnion.mp hu
      exact (hInside (hCell C hC) (hRoot (hCell C hC)) ((C.mem_finsetCells_iff _).mp hU)).mp
        (Finset.mem_filter.mp hC).2
    · intro hu
      have h := (B.mem_finsetCells_iff u).mp (Finset.mem_sdiff.mp hu).1
      obtain ⟨C, hC, hOwn⟩ := HalfOpenLatticeBox.exists_gridCell_containing levels u
        (fun j => ⟨B.lower j, (hB j).1, (h j).1⟩)
        (fun j => ⟨B.upper j, (hB j).2, (h j).2⟩)
      exact Finset.mem_biUnion.mpr ⟨C, Finset.mem_filter.mpr ⟨mem_latticeGridBoxes.mpr hC,
        (hInside hC hOwn (hRoot hC)).mp hu⟩, (C.mem_finsetCells_iff _).mpr hOwn⟩
  · intro C hC D hD hne
    apply Finset.disjoint_left.mpr
    intro u h1 h2
    exact hne ((hCell C hC).eq_of_common_site (hCell D hD) ((C.mem_finsetCells_iff _).mp h1)
      ((D.mem_finsetCells_iff _).mp h2))
  · intro C hC
    exact ⟨hCell C hC, fun j =>
      hGap j _ _ (hCell C hC j).1 (hCell C hC j).2.1 (hCell C hC j).2.2.1⟩

end ContinuousRectangleTilings

