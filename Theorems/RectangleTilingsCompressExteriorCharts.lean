import Theorems.RectangleTilingsAttachExteriorCharts
import Theorems.RectangleTilingsCohortCompressedCapGeometry

/-! One literal cut compression works for charts with different fatness. -/
set_option autoImplicit false
set_option maxHeartbeats 1900000
noncomputable section

namespace ContinuousRectangleTilings

open scoped BigOperators

variable {levels : Fin 3 → Finset ℤ} {M : ℕ+} {keep : ℕ}
  (C : ∀ j, FiniteCutCompression (levels j) M keep)

private theorem compressed_cells_disjoint {A B : HalfOpenLatticeBox 3}
    (hA : UsesCuts levels A) (hB : UsesCuts levels B)
    (hAP : ∀ j, A.lower j < A.upper j) (hBP : ∀ j, B.lower j < B.upper j)
    (hD : Disjoint A.cells B.cells) :
    Disjoint (compressCutBox C A).cells (compressCutBox C B).cells := by
  have h := compressCutBox_separated C hA hB (le_refl (0 : ℤ)) (Int.natCast_nonneg keep)
    (HalfOpenLatticeBox.separatedBy_zero_of_cells_disjoint hAP hBP hD)
  exact Set.disjoint_left.mpr fun x hx hy =>
    Finset.disjoint_left.mp (h.disjoint_finsetCells le_rfl)
      (((compressCutBox C A).mem_finsetCells_iff x).mpr hx)
      (((compressCutBox C B).mem_finsetCells_iff x).mpr hy)

namespace ExteriorFatChart

variable {fat : ℤ} {U : Finset (Site 3)} (A : ExteriorFatChart fat U)

/-- The same selected indices remain actual cells of the compressed
chart. The normal and transverse cuts are shared with every other
chart to which this compression is applied. -/
def compressCuts (hFat : 0 < fat) (hKeep : fat ≤ keep)
    (hCuts : ∀ v, UsesCuts levels (A.cell v)) :
    ExteriorFatChart fat (Finset.univ.biUnion fun v => (compressCutBox C (A.cell v)).finsetCells) where
  count := A.count
  cell v := compressCutBox C (A.cell v)
  root := A.root
  cover := rfl
  disjoint := by
    intro v w hne
    apply compressed_cells_disjoint C (hCuts v) (hCuts w) _ _ (A.disjoint hne)
    · exact fun j => sub_pos.mp (hFat.trans_le (A.width v j))
    · exact fun j => sub_pos.mp (hFat.trans_le (A.width w j))
  width v j := compressCutBox_width_ge C (hCuts v) fat hFat.le hKeep j (A.width v j)
  connected v := by
    have h := A.connected v
    induction h with
    | refl => exact .refl
    | tail _ edge prev =>
      exact prev.tail (compressCutBox_fatFace C (hCuts _) (hCuts _) hFat.le hKeep edge)

theorem stretch_compressed_chart (hCuts : ∀ v, UsesCuts levels (A.cell v)) :
    stretchRegion (fun j => (C j).stretch)
      (Finset.univ.biUnion fun v => (compressCutBox C (A.cell v)).finsetCells) = U := by
  rw [stretchRegion_biUnion]
  calc
    _ = Finset.univ.biUnion (fun v => (A.cell v).finsetCells) := by
      refine Finset.biUnion_congr rfl fun v _ => ?_
      rw [stretchRegion_box _ (fun j => (C j).mono), stretched_compressCutBox C (A.cell v) (hCuts v)]
    _ = U := A.cover

theorem charge_compressCuts {Q : Finset (Box 3)} (hQ : TwoAxisCondition Q)
    (hM : ∀ R ∈ Q, ∀ j, (R j : ℕ) ∣ (M : ℕ))
    (hFat : 0 < fat) (hKeep : fat ≤ keep) (hCuts : ∀ v, UsesCuts levels (A.cell v)) :
    finiteRegionCharge Q (Finset.univ.biUnion fun v => (compressCutBox C (A.cell v)).finsetCells) =
      finiteRegionCharge Q U := by
  let D := A.compressCuts C hFat hKeep hCuts
  have hD {v w : Fin A.count} (hne : v ≠ w) :
      Disjoint (compressCutBox C (A.cell v)).finsetCells (compressCutBox C (A.cell w)).finsetCells := by
    exact Finset.disjoint_left.mpr fun x hx hy => Set.disjoint_left.mp (D.disjoint hne)
      (((compressCutBox C (A.cell v)).mem_finsetCells_iff x).mp hx)
      (((compressCutBox C (A.cell w)).mem_finsetCells_iff x).mp hy)
  have hA {v w : Fin A.count} (hne : v ≠ w) : Disjoint (A.cell v).finsetCells (A.cell w).finsetCells := by
    exact Finset.disjoint_left.mpr fun x hx hy => Set.disjoint_left.mp (A.disjoint hne)
      (((A.cell v).mem_finsetCells_iff x).mp hx) (((A.cell w).mem_finsetCells_iff x).mp hy)
  calc
    _ = ∑ v, finiteRegionCharge Q (compressCutBox C (A.cell v)).finsetCells := by
      unfold finiteRegionCharge
      exact Finset.sum_biUnion (fun _ _ _ _ h => hD h)
    _ = ∑ v, finiteRegionCharge Q (A.cell v).finsetCells :=
      Finset.sum_congr rfl fun v _ =>
        finiteRegionCharge_compressCutBox_eq C hQ hM (hCuts v)
          (fun j => sub_nonneg.mp (hFat.le.trans (A.width v j)))
    _ = finiteRegionCharge Q (Finset.univ.biUnion fun v => (A.cell v).finsetCells) := by
      unfold finiteRegionCharge
      exact (Finset.sum_biUnion (fun _ _ _ _ h => hA h)).symm
    _ = finiteRegionCharge Q U := congrArg _ A.cover

end ExteriorFatChart

end ContinuousRectangleTilings
