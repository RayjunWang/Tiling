import Theorems.RectangleTilingsCapLeadTopologyRegistry

/-! The extra whole-stem registry is still a rod catalogue: its long
lateral axis is exempt and the late normal lead creates no width cost. -/

set_option autoImplicit false
set_option maxHeartbeats 500000
noncomputable section

namespace ContinuousRectangleTilings

open TerminalEscapes SparseDetours

private theorem topology_cons_one (x : ℤ) (v : Site 2) :
    Fin.cons (α := fun _ : Fin 3 => ℤ) x v (1 : Fin 3) = v 0 := rfl
private theorem topology_cons_two (x : ℤ) (v : Site 2) :
    Fin.cons (α := fun _ : Fin 3 => ℤ) x v (2 : Fin 3) = v 1 := rfl
attribute [local simp] topology_cons_one topology_cons_two

def capEscapeTopologyNormal : Fin 4 → Fin 3 := ![0, 1, 2, 0]

theorem capEscapeTopologyCell_rod_width (C : HalfOpenLatticeBox 2) (q : Site 2) (cut z : ℤ)
    (height wide lead cornerBound : ℕ) (upper lowerWall : Bool)
    (hC : ∀ j, C.upper j - C.lower j ≤ (cornerBound : ℤ)) :
    ∀ v j, j ≠ capEscapeTopologyNormal v →
      (capEscapeTopologyCell C q cut z height wide lead upper lowerWall v).upper j -
        (capEscapeTopologyCell C q cut z height wide lead upper lowerWall v).lower j ≤
          (max height (max wide cornerBound) : ℕ) := by
  have hC0 := hC 0
  have hC1 := hC 1
  have hh : (height : ℤ) ≤ (max height (max wide cornerBound) : ℕ) := Int.ofNat_le.mpr (le_max_left _ _)
  have hw : (wide : ℤ) ≤ (max height (max wide cornerBound) : ℕ) :=
    Int.ofNat_le.mpr ((le_max_left _ _).trans (le_max_right _ _))
  have hc : (cornerBound : ℤ) ≤ (max height (max wide cornerBound) : ℕ) :=
    Int.ofNat_le.mpr ((le_max_right _ _).trans (le_max_right _ _))
  intro v j hj
  fin_cases v <;> fin_cases j
  all_goals first | exact (hj rfl).elim | skip
  all_goals simp [capEscapeTopologyCell, capEscapeInitialColumn,
    capEscapeLeadTail, tailPrismBox, capEscapeWallStrip, capEscapeWholeStem, square] <;> omega

theorem capEscapeTopologyCell_lateral_cuts (C : HalfOpenLatticeBox 2) (q : Site 2) (cut z : ℤ)
    (height wide lead : ℕ) (upper lowerWall : Bool) (cuts : Fin 2 → Set ℤ)
    (hCuts : ∀ v j, (capEscapeLeadCell C q cut z height wide lead upper lowerWall v).lower j.succ ∈ cuts j ∧
      (capEscapeLeadCell C q cut z height wide lead upper lowerWall v).upper j.succ ∈ cuts j) :
    ∀ v j, (capEscapeTopologyCell C q cut z height wide lead upper lowerWall v).lower j.succ ∈ cuts j ∧
      (capEscapeTopologyCell C q cut z height wide lead upper lowerWall v).upper j.succ ∈ cuts j := by
  intro v j
  fin_cases v
  · exact hCuts 0 j
  · exact hCuts 1 j
  · fin_cases j
    · exact hCuts 2 0
    · cases lowerWall
      · exact ⟨(hCuts 3 1).1, (hCuts 2 1).2⟩
      · exact ⟨(hCuts 2 1).1, (hCuts 3 1).2⟩
  · exact hCuts 3 j

end ContinuousRectangleTilings
