import Theorems.RectangleTilingsCohortCommonExterior
import Theorems.RectangleTilingsAttachExteriorCharts

/-! Locate literal preselected receiver windows in the exact endpoint chart. -/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

theorem ExteriorFatChart.retains_gridCell {fat : ℤ} {region : Finset (Site 3)}
    (A : ExteriorFatChart fat region) (levels : Fin 3 → Finset ℤ)
    (hGrid : ∀ v, (A.cell v).IsGridCell levels) (window : HalfOpenLatticeBox 3)
    (hWindow : window.IsGridCell levels) (hLower : window.lower ∈ region) :
    ∃ v, A.cell v = window := by
  classical
  rw [← A.cover] at hLower
  obtain ⟨v, _, hv⟩ := Finset.mem_biUnion.mp hLower
  refine ⟨v, (hGrid v).eq_of_common_site hWindow
    (((A.cell v).mem_finsetCells_iff _).mp hv) ?_⟩
  exact fun j => ⟨le_rfl, (hWindow j).2.2.1⟩

theorem ExteriorFatChart.retains_injective_gridWindows {fat : ℤ} {region : Finset (Site 3)}
    (A : ExteriorFatChart fat region) (levels : Fin 3 → Finset ℤ)
    (hGrid : ∀ v, (A.cell v).IsGridCell levels) {κ : Type}
    (window : κ → HalfOpenLatticeBox 3) (hWindow : ∀ i, (window i).IsGridCell levels)
    (hLower : ∀ i, (window i).lower ∈ region) (hInj : Function.Injective window) :
    ∃ mark : κ → Fin A.count, Function.Injective mark ∧ ∀ i, A.cell (mark i) = window i := by
  choose mark hMark using fun i => A.retains_gridCell levels hGrid (window i) (hWindow i) (hLower i)
  exact ⟨mark, fun i j hij => hInj ((hMark i).symm.trans ((congrArg A.cell hij).trans (hMark j))), hMark⟩

end ContinuousRectangleTilings
