import Theorems.RectangleTilingsPeriodicBarRow
import Mathlib.Data.Fintype.Pigeonhole

set_option autoImplicit false

namespace ContinuousRectangleTilings.BarCocycle

private def rowSite (i j : ℤ) : Site 2 := ![i, j]

private theorem rowSite_add (a b i j : ℤ) :
    rowSite i j + rowSite a b = rowSite (i + a) (j + b) := by
  funext k
  fin_cases k <;> simp [rowSite]

private theorem shiftTiling_rowSite {p q : ℕ+} (x : TilingSpace (palette p q))
    (a b i j : ℤ) :
    (shiftTiling (-rowSite a b) x).val (rowSite i j) =
      x.val (rowSite (i + a) (j + b)) := by
  change x.val (rowSite i j - -rowSite a b) = _
  rw [sub_neg_eq_add, rowSite_add]

private theorem rowPeriodic_repeat {p q : ℕ+} (x : TilingSpace (palette p q))
    (m : ℤ) (hx : RowPeriodic x m) (i : ℤ) (n : ℕ) :
    x.val (rowSite (i + m * n) 0) = x.val (rowSite i 0) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ, mul_add, mul_one, ← add_assoc]
    exact (hx (i + m * n)).trans ih


private theorem verticalPotential_eq_of_column {p q : ℕ+} (x y : TilingSpace (palette p q))
    (height : ℕ)
    (hcol : ∀ j : ℕ, j < height → x.val (rowSite 0 j) = y.val (rowSite 0 j)) :
    (barGridEdges x).potential 0 (height : ℤ) = (barGridEdges y).potential 0 (height : ℤ) := by
  induction height with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ, FlatGridEdges.potential_step_vertical, FlatGridEdges.potential_step_vertical]
    rw [ih (fun j hj => hcol j (hj.trans (Nat.lt_succ_self n)))]
    have he : (barGridEdges x).vertical 0 (n : ℤ) = (barGridEdges y).vertical 0 (n : ℤ) := by
      change verticalEdge (BarFreeProduct.horizontalGenerator : BarFreeProduct (p : ℕ) (q : ℕ))
        BarFreeProduct.verticalGenerator x.val (rowSite 0 n) =
        verticalEdge (BarFreeProduct.horizontalGenerator : BarFreeProduct (p : ℕ) (q : ℕ))
        BarFreeProduct.verticalGenerator y.val (rowSite 0 n)
      simp only [verticalEdge, hcol n (Nat.lt_succ_self n)]
    rw [he]

/-- Parallel periodic rows that occur in one tiling have conjugate powers,
with exponents evaluated over one common positive displacement. -/
theorem horizontal_rows_conjugate_powers {p q : ℕ+}
    (x y z : TilingSpace (palette p q)) (m n height : ℕ)
    (hx : RowPeriodic x (m : ℤ)) (hy : RowPeriodic y (n : ℤ))
    (hbottom : ∀ i : ℤ, z.val (![i, 0] : Site 2) = x.val (![i, 0] : Site 2))
    (htop : ∀ i : ℤ, z.val (![i, (height : ℤ)] : Site 2) = y.val (![i, 0] : Site 2)) :
    ∃ k : ℕ, 0 < k ∧ ∃ a : BarFreeProduct (p : ℕ) (q : ℕ),
      ((barGridEdges x).potential (m : ℤ) 0) ^ (n * k) =
        a * ((barGridEdges y).potential (n : ℤ) 0) ^ (m * k) * a⁻¹ := by
  letI : Finite (TileLabel (palette p q)) := Finite.of_injective
    (fun l : TileLabel (palette p q) => (⟨l.tile, l.offset⟩ : Σ R : ↥(palette p q), Offset R.val))
    (fun _ _ h => congrArg (fun r : Σ R : ↥(palette p q), Offset R.val =>
      (⟨r.1, r.2⟩ : TileLabel (palette p q))) h)
  let line (a : ℕ) (j : Fin height) := z.val (rowSite ((m * n * a : ℕ) : ℤ) (j.val : ℤ))
  obtain ⟨a, b, hab, hrep⟩ := Finite.exists_ne_map_eq_of_infinite line
  have hrr : ∃ a b : ℕ, a < b ∧ line a = line b := by
    rcases lt_or_gt_of_ne hab with h | h
    · exact ⟨a, b, h, hrep⟩
    · exact ⟨b, a, h, hrep.symm⟩
  obtain ⟨a, b, hab', hrepeat⟩ := hrr
  let k := b - a
  let left := ((m * n * a : ℕ) : ℤ)
  let width := ((m * n * k : ℕ) : ℤ)
  have hwidth : left + width = ((m * n * b : ℕ) : ℤ) := by
    change ((m * n * a : ℕ) : ℤ) + ((m * n * (b - a) : ℕ) : ℤ) = _
    rw [← Nat.cast_add, ← Nat.mul_add, Nat.add_sub_of_le hab'.le]
  let w := shiftTiling (-rowSite left 0) z
  let top := shiftTiling (-rowSite 0 (height : ℤ)) w
  let right := shiftTiling (-rowSite width 0) w

  have hrow (i : ℤ) : w.val (rowSite i 0) = x.val (rowSite i 0) := by
    calc
      _ = z.val (rowSite (i + left) 0) := by
        simpa only [w, add_zero] using (shiftTiling_rowSite z left 0 i 0)
      _ = x.val (rowSite (i + left) 0) := hbottom _
      _ = _ := by
        simpa only [left, Nat.cast_mul, mul_assoc] using
          rowPeriodic_repeat x (m : ℤ) hx i (n * a)
  have hrowTop (i : ℤ) : top.val (rowSite i 0) = y.val (rowSite i 0) := by
    calc
      _ = w.val (rowSite i (height : ℤ)) := by
        simpa only [top, add_zero, zero_add] using (shiftTiling_rowSite w 0 (height : ℤ) i 0)
      _ = z.val (rowSite (i + left) (height : ℤ)) := by
        simpa only [w, add_zero] using (shiftTiling_rowSite z left 0 i (height : ℤ))
      _ = y.val (rowSite (i + left) 0) := htop _
      _ = _ := by
        simpa only [left, Nat.cast_mul, mul_assoc, mul_left_comm, mul_comm] using
          rowPeriodic_repeat y (n : ℤ) hy i (m * a)
  have hcolumn (j : ℕ) (hj : j < height) : right.val (rowSite 0 j) = w.val (rowSite 0 j) := by
    calc
      _ = w.val (rowSite width j) := by
        simpa only [right, add_zero, zero_add] using (shiftTiling_rowSite w width 0 0 (j : ℤ))
      _ = z.val (rowSite (width + left) j) := by
        simpa only [w, add_zero] using (shiftTiling_rowSite z left 0 width (j : ℤ))
      _ = z.val (rowSite left j) := by
        rw [add_comm width left, hwidth]
        exact (congrFun hrepeat (⟨j, hj⟩ : Fin height)).symm
      _ = _ := by
        simpa only [w, add_zero, zero_add] using (shiftTiling_rowSite z left 0 0 (j : ℤ)).symm

  have hB : (barGridEdges w).potential width 0 =
      ((barGridEdges x).potential (m : ℤ) 0) ^ (n * k) := by
    rw [barPotential_eq_of_row_eq w x hrow]
    simpa only [width, mul_assoc] using barPotential_period_mul x m hx (n * k)
  have hT : (barGridEdges top).potential width 0 =
      ((barGridEdges y).potential (n : ℤ) 0) ^ (m * k) := by
    rw [barPotential_eq_of_row_eq top y hrowTop]
    simpa only [width, mul_assoc, mul_comm, mul_left_comm] using
      barPotential_period_mul y n hy (m * k)
  have hRight := verticalPotential_eq_of_column right w height hcolumn
  have h1 := barPotential_add w width 0 0 (height : ℤ)
  have h2 := barPotential_add w 0 (height : ℤ) width 0
  simp only [add_zero, zero_add] at h1 h2
  have hgroup : (barGridEdges w).potential width 0 * (barGridEdges right).potential 0 (height : ℤ) =
      (barGridEdges w).potential 0 (height : ℤ) * (barGridEdges top).potential width 0 :=
    h1.symm.trans h2
  rw [hB, hRight, hT] at hgroup
  let a₀ := (barGridEdges w).potential 0 (height : ℤ)
  refine ⟨k, Nat.sub_pos_of_lt hab', a₀, ?_⟩
  apply mul_right_cancel (b := a₀)
  simpa only [mul_assoc, inv_mul_cancel, mul_one] using hgroup

end ContinuousRectangleTilings.BarCocycle
