import Theorems.RectangleTilingsCapCornerLeadTail
import Theorems.RectangleTilingsProducerWindowGeometry

/-! Extend only the final receiver in the outgoing normal direction.
Its short sides and the other three cells are unchanged. The resulting
producer seed clears every earlier piece of its own relay by a late gap. -/

set_option autoImplicit false
set_option maxHeartbeats 250000
noncomputable section

namespace ContinuousRectangleTilings

open TerminalEscapes SparseDetours

private theorem lead_cons3_one (x : ℤ) (v : Site 2) :
    Fin.cons (α := fun _ : Fin 3 => ℤ) x v (1 : Fin 3) = v 0 := rfl
private theorem lead_cons3_two (x : ℤ) (v : Site 2) :
    Fin.cons (α := fun _ : Fin 3 => ℤ) x v (2 : Fin 3) = v 1 := rfl
attribute [local simp] lead_cons3_one lead_cons3_two

theorem capEscapeLeadTail_union (q : Site 2) (z : ℤ) (height wide lead : ℕ) (upper : Bool) :
    (capEscapeLeadTail q z height wide lead upper).finsetCells =
      (tailPrismBox z height (square wide q)).finsetCells ∪
        ((tailPrismBox z height (square wide q)).farLayerBox 0 upper lead).finsetCells := by
  have hh : (0 : ℤ) ≤ height := Int.natCast_nonneg _
  have hl : (0 : ℤ) ≤ lead := Int.natCast_nonneg _
  ext u
  simp only [Finset.mem_union]
  have mem (R : HalfOpenLatticeBox 3) : u ∈ R.finsetCells ↔
      R.lower 0 ≤ u 0 ∧ u 0 < R.upper 0 ∧ ∀ j : Fin 2, R.lower j.succ ≤ u j.succ ∧ u j.succ < R.upper j.succ := by
    rw [HalfOpenLatticeBox.mem_finsetCells_iff]
    constructor
    · intro h; exact ⟨(h 0).1, (h 0).2, fun j => h j.succ⟩
    · rintro ⟨h0, h0', h⟩ j; exact Fin.cases ⟨h0, h0'⟩ h j
  simp only [mem]
  cases upper <;> simp [capEscapeLeadTail, HalfOpenLatticeBox.farLayerBox,
    HalfOpenLatticeBox.axisSlab, tailPrismBox, Nat.cast_add] <;> omega

theorem capEscapeLeadCell_pairwise (C : HalfOpenLatticeBox 2) (q : Site 2) (cut z : ℤ)
    (height wide lead : ℕ) (upper lowerWall : Bool)
    (hDirection : if upper then z + (height : ℤ) ≤ cut else cut ≤ z)
    (hTurn : if lowerWall then C.upper 1 ≤ q 1 else q 1 + (wide : ℤ) ≤ C.lower 1) :
    Pairwise fun v w => Disjoint
      (capEscapeLeadCell C q cut z height wide lead upper lowerWall v).finsetCells
      (capEscapeLeadCell C q cut z height wide lead upper lowerWall w).finsetCells := by
  classical
  intro v w hvw
  apply Finset.disjoint_left.mpr
  intro p hp hq
  have hp0 := ((capEscapeLeadCell C q cut z height wide lead upper lowerWall v).mem_finsetCells_iff p).mp hp 0
  have hp2 := ((capEscapeLeadCell C q cut z height wide lead upper lowerWall v).mem_finsetCells_iff p).mp hp 2
  have hq0 := ((capEscapeLeadCell C q cut z height wide lead upper lowerWall w).mem_finsetCells_iff p).mp hq 0
  have hq2 := ((capEscapeLeadCell C q cut z height wide lead upper lowerWall w).mem_finsetCells_iff p).mp hq 2
  fin_cases v <;> fin_cases w
  all_goals first | exact (hvw rfl).elim | skip
  all_goals cases upper <;> cases lowerWall <;>
    simp [capEscapeLeadCell, capEscapeLeadTail, capEscapeChainCell, capEscapeInitialColumn,
      capEscapeWallStrip, capEscapeTrimmedTurn, tailPrismBox, square, Nat.cast_add] at hp0 hp2 hq0 hq2 hDirection hTurn <;> omega
theorem capEscapeLeadCell_fat (C : HalfOpenLatticeBox 2) (q : Site 2) (cut z : ℤ)
    (height wide lead fat : ℕ) (upper lowerWall : Bool)
    (hHeight : fat ≤ height) (hWide : fat ≤ wide)
    (hC : ∀ j, (fat : ℤ) ≤ C.upper j - C.lower j)
    (hColumn : if upper then z + (height : ℤ) + fat ≤ cut else cut + (fat : ℤ) ≤ z)
    (hTurn : if lowerWall then C.upper 1 + (fat : ℤ) ≤ q 1 else q 1 + (wide : ℤ) + fat ≤ C.lower 1) :
    ∀ v j, (fat : ℤ) ≤ (capEscapeLeadCell C q cut z height wide lead upper lowerWall v).upper j -
      (capEscapeLeadCell C q cut z height wide lead upper lowerWall v).lower j := by
  intro v j
  by_cases hv : v = 3
  · subst v
    simp only [capEscapeLeadCell]
    refine Fin.cases ?_ (fun k => ?_) j
    · have hh : (fat : ℤ) ≤ height := Int.ofNat_le.mpr hHeight
      have hl : (0 : ℤ) ≤ lead := Int.natCast_nonneg _
      cases upper <;> simp [capEscapeLeadTail, tailPrismBox, Nat.cast_add] <;> omega
    · simpa [capEscapeLeadTail, tailPrismBox, square] using Int.ofNat_le.mpr hWide
  · simpa only [capEscapeLeadCell, if_neg hv] using
      capEscapeChainCell_fat C q cut z height wide fat upper lowerWall hHeight hWide hC hColumn hTurn v j

theorem capEscapeLeadCell_contacts (C : HalfOpenLatticeBox 2) (q : Site 2) (cut z : ℤ)
    (height wide lead fat : ℕ) (upper lowerWall : Bool)
    (hHeight : fat ≤ height) (hWide : fat ≤ wide)
    (hC : ∀ j, (fat : ℤ) ≤ C.upper j - C.lower j) :
    FatRectangularFaceAdjacent fat
      (capEscapeLeadCell C q cut z height wide lead upper lowerWall 0)
      (capEscapeLeadCell C q cut z height wide lead upper lowerWall 1) ∧
    FatRectangularFaceAdjacent fat
      (capEscapeLeadCell C q cut z height wide lead upper lowerWall 1)
      (capEscapeLeadCell C q cut z height wide lead upper lowerWall 2) ∧
    FatRectangularFaceAdjacent fat
      (capEscapeLeadCell C q cut z height wide lead upper lowerWall 2)
      (capEscapeLeadCell C q cut z height wide lead upper lowerWall 3) := by
  obtain ⟨h01, h12, _⟩ := capEscapeChainCell_contacts C q cut z height wide fat upper lowerWall hHeight hWide hC
  refine ⟨by simpa [capEscapeLeadCell] using h01, by simpa [capEscapeLeadCell] using h12, ?_⟩
  refine ⟨2, ?_, ?_⟩
  · cases lowerWall <;>
      simp [capEscapeLeadCell, capEscapeChainCell, capEscapeTrimmedTurn, capEscapeLeadTail, tailPrismBox, square]
  · intro j hj
    fin_cases j
    · have hh : (fat : ℤ) ≤ height := Int.ofNat_le.mpr hHeight
      have hl : (0 : ℤ) ≤ lead := Int.natCast_nonneg _
      cases upper <;>
        simp [capEscapeLeadCell, capEscapeChainCell, capEscapeLeadTail, tailPrismBox, Nat.cast_add] <;> omega
    · simpa [capEscapeLeadCell, capEscapeChainCell, capEscapeTrimmedTurn, capEscapeLeadTail, tailPrismBox, square] using hWide
    · exact (hj rfl).elim

end ContinuousRectangleTilings
