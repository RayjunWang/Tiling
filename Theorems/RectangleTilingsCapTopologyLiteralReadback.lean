import Theorems.RectangleTilingsCapLeadTopologyRegistry
import Theorems.RectangleTilingsCapCornerLeadGeometry

/-! Every unchanged literal positive relay cell lies in its matching
topology registry cell. Only the turn is enlarged to the whole stem. -/

set_option autoImplicit false
set_option maxHeartbeats 350000
noncomputable section

namespace ContinuousRectangleTilings

open TerminalEscapes SparseDetours

theorem capEscapeLeadCell_nested_topologyCell (C : HalfOpenLatticeBox 2) (q : Site 2)
    (cut z : ℤ) (height wide lead : ℕ) (upper lowerWall : Bool)
    (hOrder : ∀ v j, (capEscapeLeadCell C q cut z height wide lead upper lowerWall v).lower j ≤
      (capEscapeLeadCell C q cut z height wide lead upper lowerWall v).upper j) :
    ∀ v, (capEscapeLeadCell C q cut z height wide lead upper lowerWall v).IsNestedIn
      (capEscapeTopologyCell C q cut z height wide lead upper lowerWall v) := by
  intro v j
  fin_cases v
  · exact ⟨le_rfl, hOrder 0 j, le_rfl⟩
  · exact ⟨le_rfl, hOrder 1 j, le_rfl⟩
  · refine Fin.cases ?_ (fun k => ?_) j
    · exact ⟨le_rfl, hOrder 2 0, le_rfl⟩
    · fin_cases k
      · exact ⟨le_rfl, hOrder 2 1, le_rfl⟩
      · have hw : (0 : ℤ) ≤ wide := Int.natCast_nonneg _
        cases lowerWall
        · have ho := hOrder 2 2
          change q 1 ≤ q 1 + (wide : ℤ) ∧ q 1 + (wide : ℤ) ≤ C.lower 1 ∧ C.lower 1 ≤ C.lower 1
          exact ⟨by omega, ho, le_rfl⟩
        · have ho := hOrder 2 2
          change C.upper 1 ≤ C.upper 1 ∧ C.upper 1 ≤ q 1 ∧ q 1 ≤ q 1 + (wide : ℤ)
          exact ⟨le_rfl, ho, by omega⟩
  · exact ⟨le_rfl, hOrder 3 j, le_rfl⟩

theorem capEscapeLeadCell_nested_topologyCell_of_geometry (C : HalfOpenLatticeBox 2) (q : Site 2)
    (cut z : ℤ) (height wide lead : ℕ) (upper lowerWall : Bool)
    (hC : ∀ j, C.lower j ≤ C.upper j)
    (hDirection : if upper then z + (height : ℤ) ≤ cut else cut ≤ z)
    (hTurn : if lowerWall then C.upper 1 ≤ q 1 else q 1 + (wide : ℤ) ≤ C.lower 1) :
    ∀ v, (capEscapeLeadCell C q cut z height wide lead upper lowerWall v).IsNestedIn
      (capEscapeTopologyCell C q cut z height wide lead upper lowerWall v) := by
  have hFat := capEscapeLeadCell_fat C q cut z height wide lead 0 upper lowerWall
    (Nat.zero_le _) (Nat.zero_le _) (fun j => by have h := hC j; simpa using sub_nonneg.mpr h)
    (by simpa using hDirection) (by simpa using hTurn)
  exact capEscapeLeadCell_nested_topologyCell C q cut z height wide lead upper lowerWall
    (fun v j => by have h := hFat v j; omega)

end ContinuousRectangleTilings
