import Theorems.RectangleTilingsNativeInputContact
import Theorems.RectangleTilingsCompressProtectedChart

/-! Keep the original F/G input and its literal entrance in the shared cut atlas. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section

namespace ContinuousRectangleTilings

namespace CohortInputBoxChart

variable {fat : ℤ} {input : Finset (Site 3)} {window : HalfOpenLatticeBox 3}
  (A : CohortInputBoxChart fat input window)

def asExteriorChart : ExteriorFatChart fat input :=
  ⟨A.count, A.box, A.entrance, A.union_eq,
    fun k l h => Set.disjoint_left.mpr fun x hx hy =>
      Finset.disjoint_left.mp (A.disjoint h) (((A.box k).mem_finsetCells_iff x).mpr hx)
        (((A.box l).mem_finsetCells_iff x).mpr hy),
    A.fat, A.connected⟩

/-- Compression retains both genuine G pieces and the exact attached
arm interface, along with each literal F input cell. -/
def compressCuts {levels : Fin 3 → Finset ℤ} {period : ℕ+} {keep : ℕ}
    (C : ∀ j, FiniteCutCompression (levels j) period keep) (hFat : 0 < fat) (hKeep : fat ≤ keep)
    (hCuts : ∀ v, UsesCuts levels (A.box v)) (hWindow : UsesCuts levels window) :
    CohortInputBoxChart fat
      (Finset.univ.biUnion fun v => (compressCutBox C (A.box v)).finsetCells) (compressCutBox C window) := by
  let D := A.asExteriorChart.compressCuts C hFat hKeep hCuts
  refine ⟨D.count, A.count_le, D.cell, D.root, D.width, ?_, D.cover, ?_, D.connected⟩
  · intro a b hne
    apply Finset.disjoint_left.mpr
    intro x hx hy
    exact Set.disjoint_left.mp (D.disjoint hne)
      (((D.cell a).mem_finsetCells_iff x).mp hx) (((D.cell b).mem_finsetCells_iff x).mp hy)
  · exact compressCutBox_fatFace C (hCuts A.entrance) hWindow hFat.le hKeep A.attaches

theorem stretch_compressed_input {levels : Fin 3 → Finset ℤ} {period : ℕ+} {keep : ℕ}
    (C : ∀ j, FiniteCutCompression (levels j) period keep) (hCuts : ∀ v, UsesCuts levels (A.box v)) :
    stretchRegion (fun j => (C j).stretch)
      (Finset.univ.biUnion fun v => (compressCutBox C (A.box v)).finsetCells) = input :=
  A.asExteriorChart.stretch_compressed_chart C hCuts

end CohortInputBoxChart

end ContinuousRectangleTilings
