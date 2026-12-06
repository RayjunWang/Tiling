import Theorems.RectangleTilingsBarCocycle
import Theorems.RectangleTilingsBarGroup
import Theorems.RectangleTilingsGridCocycle

set_option autoImplicit false

namespace ContinuousRectangleTilings.BarCocycle

open BarFreeProduct

private def gridSite (i j : ℤ) : Site 2 := ![i, j]

private theorem gridSite_east (i j : ℤ) :
    gridSite (i + 1) j = gridSite i j + unitSite 0 := by
  funext k
  fin_cases k <;> simp [gridSite, unitSite]

private theorem gridSite_north (i j : ℤ) :
    gridSite i (j + 1) = gridSite i j + unitSite 1 := by
  funext k
  fin_cases k <;> simp [gridSite, unitSite]

/-- The flat connection attached to a planar bar tiling, with values in the
    free product of the two cyclic groups. -/
def barGridEdges {p q : ℕ+} (x : TilingSpace (palette p q)) :
    FlatGridEdges (BarFreeProduct (p : ℕ) (q : ℕ)) where
  horizontal i j := horizontalEdge horizontalGenerator verticalGenerator x.val (gridSite i j)
  vertical i j := verticalEdge horizontalGenerator verticalGenerator x.val (gridSite i j)
  square i j := by
    rw [gridSite_east, gridSite_north]
    exact square_flat horizontalGenerator verticalGenerator horizontalGenerator_pow
      verticalGenerator_pow x.property (gridSite i j)

/-- The planar bar cocycle has the expected two residues for the displacement. -/
theorem residues_barPotential {p q : ℕ+} (x : TilingSpace (palette p q)) (i j : ℤ) :
    residues ((barGridEdges x).potential i j) =
      (Multiplicative.ofAdd (i : ZMod (p : ℕ)), Multiplicative.ofAdd (j : ZMod (q : ℕ))) := by
  let C := (barGridEdges x).map residues
  have hh (a b : ℤ) : C.horizontal a b = (Multiplicative.ofAdd 1, 1) := by
    simp [C, FlatGridEdges.map, barGridEdges, horizontalEdge]
  have hv (a b : ℤ) : C.vertical a b = (1, Multiplicative.ofAdd 1) := by
    simp [C, FlatGridEdges.map, barGridEdges, verticalEdge]
  rw [← (barGridEdges x).potential_map residues]
  change C.potential i j = _
  rw [C.potential_of_constant _ _ hh hv]
  ext <;> simp [← ofAdd_zsmul, zsmul_eq_mul]

private theorem gridSite_add (a b i j : ℤ) :
    gridSite (a + i) (b + j) = gridSite a b + gridSite i j := by
  funext k
  fin_cases k <;> simp [gridSite]

private theorem barGridEdges_shift {p q : ℕ+} (x : TilingSpace (palette p q)) (a b : ℤ) :
    barGridEdges (shiftTiling (-gridSite a b) x) = (barGridEdges x).translated a b := by
  let h : BarFreeProduct (p : ℕ) (q : ℕ) := horizontalGenerator
  let v : BarFreeProduct (p : ℕ) (q : ℕ) := verticalGenerator
  ext i j
  · change horizontalEdge h v (shift (-gridSite a b) x.val) (gridSite i j) =
      horizontalEdge h v x.val (gridSite (a + i) (b + j))
    rw [gridSite_add, add_comm (gridSite a b)]
    simp [horizontalEdge, shift]
  · change verticalEdge h v (shift (-gridSite a b) x.val) (gridSite i j) =
      verticalEdge h v x.val (gridSite (a + i) (b + j))
    rw [gridSite_add, add_comm (gridSite a b)]
    simp [verticalEdge, shift]

theorem barPotential_add {p q : ℕ+} (x : TilingSpace (palette p q)) (a b i j : ℤ) :
    (barGridEdges x).potential (a + i) (b + j) =
      (barGridEdges x).potential a b *
        (barGridEdges (shiftTiling (-(![a, b] : Site 2)) x)).potential i j := by
  change _ = (barGridEdges x).potential a b *
    (barGridEdges (shiftTiling (-gridSite a b) x)).potential i j
  rw [barGridEdges_shift]
  exact (barGridEdges x).potential_add a b i j

end ContinuousRectangleTilings.BarCocycle
