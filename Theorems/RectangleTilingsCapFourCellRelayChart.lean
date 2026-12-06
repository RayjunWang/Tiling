import Theorems.RectangleTilingsCapRelayPositive

/-! A four-cell chain keeps the literal cap-facing column, wall strip,
clipped turn strip and far landing room. -/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

def capFourCellRelayChart (fat : ℕ) (cell : Fin 4 → HalfOpenLatticeBox 3)
    (hWidth : ∀ v j, (fat : ℤ) ≤ (cell v).upper j - (cell v).lower j)
    (hPair : Pairwise fun v w => Disjoint (cell v).cells (cell w).cells)
    (h01 : FatRectangularFaceAdjacent fat (cell 0) (cell 1))
    (h12 : FatRectangularFaceAdjacent fat (cell 1) (cell 2))
    (h23 : FatRectangularFaceAdjacent fat (cell 2) (cell 3)) :
    ExteriorFatChart fat (Finset.univ.biUnion fun v => (cell v).finsetCells) := by
  let edge (v w : Fin 4) := FatRectangularFaceAdjacent (fat : ℤ) (cell v) (cell w)
  have hFirst : Relation.ReflTransGen edge 0 1 := Relation.ReflTransGen.single h01
  have hSecond : Relation.ReflTransGen edge 0 2 := hFirst.tail h12
  have hThird : Relation.ReflTransGen edge 0 3 := hSecond.tail h23
  refine ⟨4, cell, 0, rfl, hPair, hWidth, ?_⟩
  intro v
  fin_cases v
  · exact .refl
  · exact hFirst
  · exact hSecond
  · exact hThird

theorem capFourCellRelayChart_closedFace (fat : ℕ) (hFat : 0 < fat)
    (cell : Fin 4 → HalfOpenLatticeBox 3)
    (hWidth : ∀ v j, (fat : ℤ) ≤ (cell v).upper j - (cell v).lower j)
    (hPair : Pairwise fun v w => Disjoint (cell v).cells (cell w).cells)
    (h01 : FatRectangularFaceAdjacent fat (cell 0) (cell 1))
    (h12 : FatRectangularFaceAdjacent fat (cell 1) (cell 2))
    (h23 : FatRectangularFaceAdjacent fat (cell 2) (cell 3))
    (cap : HalfOpenLatticeBox 3) (upper : Bool)
    (hCap : ∀ j, cap.lower j < cap.upper j)
    (hAway : Disjoint (Finset.univ.biUnion fun v => (cell v).finsetCells) cap.finsetCells)
    (hLateral : ∀ j ≠ (0 : Fin 3), cap.lower j ≤ (cell 0).lower j ∧ (cell 0).upper j ≤ cap.upper j)
    (hFace : if upper then (cell 0).upper 0 = cap.lower 0 else (cell 0).lower 0 = cap.upper 0) :
    (capFourCellRelayChart fat cell hWidth hPair h01 h12 h23).closedFace (0 : Fin 4) 0 upper :=
  (capFourCellRelayChart fat cell hWidth hPair h01 h12 h23).closedFace_of_full_obstacle
    (Int.natCast_pos.mpr hFat) (0 : Fin 4) cap 0 upper hAway hCap hLateral hFace

end ContinuousRectangleTilings
