import Theorems.RectangleTilingsCapCornerEscapeChain
import Theorems.RectangleTilingsPrivateCapProducerGeometry

/-! Exact original-column, phase and neighborhood readbacks of the
disjoint four-cell corner relay. -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section

namespace ContinuousRectangleTilings

open TerminalEscapes SparseDetours

theorem capEscapeInitialColumn_eq_inward (C : HalfOpenLatticeBox 2) (cut z : ℤ)
    (height depth : ℕ) (upper : Bool)
    (hDepth : if upper then z + (height : ℤ) = cut - depth else z = cut + (depth : ℤ)) :
    capEscapeInitialColumn C cut z height upper = inwardCapPrism cut depth upper C := by
  apply HalfOpenLatticeBox.ext <;> funext j <;> refine Fin.cases ?_ (fun _ => ?_) j
  all_goals cases upper <;>
    simp [capEscapeInitialColumn, inwardCapPrism, tailPrismBox] at hDepth ⊢ <;> omega

theorem capEscapeChainCell_normal_phases (C : HalfOpenLatticeBox 2) (q : Site 2) (cut z : ℤ)
    (height wide M : ℕ) (upper lowerWall : Bool)
    (hZ : z ≡ cut [ZMOD (M : ℤ)]) (hHeight : M ∣ height) :
    ∀ v, (capEscapeChainCell C q cut z height wide upper lowerWall v).lower 0 ≡ cut [ZMOD (M : ℤ)] ∧
      (capEscapeChainCell C q cut z height wide upper lowerWall v).upper 0 ≡ cut [ZMOD (M : ℤ)] := by
  have hH : (height : ℤ) ≡ 0 [ZMOD (M : ℤ)] :=
    Int.modEq_zero_iff_dvd.mpr (Int.natCast_dvd_natCast.mpr hHeight)
  have hE : z + (height : ℤ) ≡ cut [ZMOD (M : ℤ)] := by simpa only [add_zero] using hZ.add hH
  have hSelf : cut ≡ cut [ZMOD (M : ℤ)] := Int.ModEq.refl cut
  intro v
  fin_cases v
  · cases upper
    · simpa [capEscapeChainCell, capEscapeInitialColumn] using And.intro hSelf hZ
    · simpa [capEscapeChainCell, capEscapeInitialColumn] using And.intro hE hSelf
  all_goals simpa [capEscapeChainCell, tailPrismBox] using And.intro hZ hE

theorem capEscapeChainCell_lateral_neighborhood (C : HalfOpenLatticeBox 2) (q : Site 2)
    (cut z : ℤ) (height wide : ℕ) (upper lowerWall : Bool) (reach : ℤ)
    (_hReach : 0 ≤ reach) (hNear : ∀ j, |q j - C.lower j| ≤ reach)
    (hC : ∀ j, C.lower j ≤ C.upper j) :
    ∀ v j, C.lower j - (reach + (wide : ℤ)) ≤
        (capEscapeChainCell C q cut z height wide upper lowerWall v).lower j.succ ∧
      (capEscapeChainCell C q cut z height wide upper lowerWall v).upper j.succ ≤
        C.upper j + (reach + (wide : ℤ)) := by
  have hw : (0 : ℤ) ≤ wide := Int.natCast_nonneg _
  have hn0 := abs_le.mp (hNear 0)
  have hn1 := abs_le.mp (hNear 1)
  have hc0 := hC 0
  have hc1 := hC 1
  intro v j
  have hn := abs_le.mp (hNear j)
  have hc := hC j
  fin_cases v
  · change C.lower j - (reach + (wide : ℤ)) ≤ C.lower j ∧ C.upper j ≤ C.upper j + (reach + (wide : ℤ))
    omega
  · fin_cases j
    · change C.lower 0 - (reach + (wide : ℤ)) ≤ min (C.lower 0) (q 0) ∧
        max (C.upper 0) (q 0 + wide) ≤ C.upper 0 + (reach + (wide : ℤ))
      constructor
      · exact le_min (by omega) (by omega)
      · exact max_le (by omega) (by omega)
    · change C.lower 1 - (reach + (wide : ℤ)) ≤ C.lower 1 ∧ C.upper 1 ≤ C.upper 1 + (reach + (wide : ℤ))
      omega
  · fin_cases j
    · change C.lower 0 - (reach + (wide : ℤ)) ≤ q 0 ∧ q 0 + wide ≤ C.upper 0 + (reach + (wide : ℤ))
      omega
    · change C.lower 1 - (reach + (wide : ℤ)) ≤ (if lowerWall then C.upper 1 else q 1 + wide) ∧
        (if lowerWall then q 1 else C.lower 1) ≤ C.upper 1 + (reach + (wide : ℤ))
      cases lowerWall <;> simp only [Bool.false_eq_true, if_false, if_true] <;> omega
  · change C.lower j - (reach + (wide : ℤ)) ≤ q j ∧ q j + wide ≤ C.upper j + (reach + (wide : ℤ))
    omega

theorem capEscapeTrimmedTurn_union_exact (C : HalfOpenLatticeBox 2) (q : Site 2) (wide : ℕ)
    (lowerWall : Bool) (hC : ∀ j, C.lower j ≤ C.upper j)
    (hTurn : if lowerWall then C.upper 1 ≤ q 1 else q 1 + (wide : ℤ) ≤ C.lower 1) :
    (capEscapeWallStrip C (q 0) wide).finsetCells ∪ (capEscapeTurnStrip C q wide).finsetCells =
      (capEscapeWallStrip C (q 0) wide).finsetCells ∪
        ((capEscapeTrimmedTurn C q wide lowerWall).finsetCells ∪ (square wide q).finsetCells) := by
  have mem (B : HalfOpenLatticeBox 2) (p : Site 2) : p ∈ B.finsetCells ↔
      B.lower 0 ≤ p 0 ∧ p 0 < B.upper 0 ∧ B.lower 1 ≤ p 1 ∧ p 1 < B.upper 1 := by
    rw [HalfOpenLatticeBox.mem_finsetCells_iff]
    constructor
    · intro hp
      exact ⟨(hp 0).1, (hp 0).2, (hp 1).1, (hp 1).2⟩
    · rintro ⟨h0, h0', h1, h1'⟩ j
      fin_cases j
      · exact ⟨h0, h0'⟩
      · exact ⟨h1, h1'⟩
  have hC1 := hC 1
  have hw : (0 : ℤ) ≤ wide := Int.natCast_nonneg _
  have hxL := min_le_right (C.lower 0) (q 0)
  have hxU := le_max_right (C.upper 0) (q 0 + (wide : ℤ))
  ext p
  simp only [Finset.mem_union, mem]
  cases lowerWall
  · simp only [Bool.false_eq_true, if_false] at hTurn
    have hl : min (C.lower 1) (q 1) = q 1 := min_eq_right (by omega)
    have hu : max (C.upper 1) (q 1 + (wide : ℤ)) = C.upper 1 := max_eq_left (by omega)
    simp only [capEscapeWallStrip, capEscapeTurnStrip, capEscapeTrimmedTurn, square,
      Matrix.cons_val_zero, Matrix.cons_val_one, Bool.false_eq_true, if_false, hl, hu]
    omega
  · simp only [if_true] at hTurn
    have hl : min (C.lower 1) (q 1) = C.lower 1 := min_eq_left (by omega)
    have hu : max (C.upper 1) (q 1 + (wide : ℤ)) = q 1 + (wide : ℤ) := max_eq_right (by omega)
    simp only [capEscapeWallStrip, capEscapeTurnStrip, capEscapeTrimmedTurn, square,
      Matrix.cons_val_zero, Matrix.cons_val_one, if_true, hl, hu]
    omega

end ContinuousRectangleTilings
