import Theorems.RectangleTilingsCapCornerReservedBand
import Theorems.RectangleTilingsFixedMeshRodGridReadback

/-! The original cap, all relay components and its outgoing layer have
literal lateral endpoints on the same fine grid. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section

namespace ContinuousRectangleTilings

open SparseDetours TerminalEscapes

theorem capEscapeLead_lateral_readback (C : HalfOpenLatticeBox 2) (q : Site 2) (cut z : ℤ)
    (height wide lead : ℕ) (upper lowerWall : Bool) :
    let cell := capEscapeLeadCell C q cut z height wide lead upper lowerWall
    let L := fun v => tailLatticeBox (cell v)
    L 0 = C ∧ L 1 = capEscapeWallStrip C (q 0) wide ∧
      L 2 = capEscapeTrimmedTurn C q wide lowerWall ∧ L 3 = square wide q := ⟨rfl, rfl, rfl, rfl⟩

theorem capEscapeLead_lateral_contained (C : HalfOpenLatticeBox 2) (q : Site 2) (cut z : ℤ)
    (height wide lead outputHeight : ℕ) (upper lowerWall : Bool)
    (hC : ∀ j, C.lower j ≤ C.upper j)
    (hTurn : if lowerWall then C.upper 1 ≤ q 1 else q 1 + (wide : ℤ) ≤ C.lower 1) :
    let cell := capEscapeLeadCell C q cut z height wide lead upper lowerWall
    let envelope := capEscapeEnvelope C q wide
    (∀ v, (tailLatticeBox (cell v)).IsNestedIn envelope) ∧
    (tailLatticeBox ((cell 3).farLayerBox 0 upper outputHeight)).IsNestedIn envelope := by
  intro cell envelope
  obtain ⟨hC', hWall, hStrip, hWide⟩ := capEscapeEnvelope_components C q wide hC
  have hTrim := capEscapeTrimmedTurn_nested C q wide lowerWall hC hTurn
  have hTurn' : (capEscapeTrimmedTurn C q wide lowerWall).IsNestedIn envelope := fun j =>
    ⟨(hStrip j).1.trans (hTrim j).1, (hTrim j).2.1, (hTrim j).2.2.trans (hStrip j).2.2⟩
  constructor
  · intro v
    fin_cases v
    · exact hC'
    · exact hWall
    · exact hTurn'
    · exact hWide
  · have hFar : tailLatticeBox ((cell 3).farLayerBox 0 upper outputHeight) = tailLatticeBox (cell 3) := by
      apply HalfOpenLatticeBox.ext <;> funext j <;> cases upper <;>
        simp [HalfOpenLatticeBox.farLayerBox, HalfOpenLatticeBox.axisSlab, tailLatticeBox]
    rw [hFar]
    exact hWide

theorem capEscapeLead_lateral_grid (C : HalfOpenLatticeBox 2) (q : Site 2) (cut z : ℤ)
    (height wide lead : ℕ) (upper lowerWall : Bool) (levels : Fin 2 → Finset ℤ)
    (hC : ∀ j, C.lower j ∈ levels j ∧ C.upper j ∈ levels j)
    (hq : ∀ j, q j ∈ levels j ∧ q j + (wide : ℤ) ∈ levels j) :
    ∀ v j, (capEscapeLeadCell C q cut z height wide lead upper lowerWall v).lower j.succ ∈ levels j ∧
      (capEscapeLeadCell C q cut z height wide lead upper lowerWall v).upper j.succ ∈ levels j := by
  intro v j
  change (tailLatticeBox (capEscapeLeadCell C q cut z height wide lead upper lowerWall v)).lower j ∈ levels j ∧
    (tailLatticeBox (capEscapeLeadCell C q cut z height wide lead upper lowerWall v)).upper j ∈ levels j
  fin_cases v
  · exact hC j
  · fin_cases j
    · change min (C.lower 0) (q 0) ∈ levels 0 ∧ max (C.upper 0) (q 0 + wide) ∈ levels 0
      constructor
      · rw [min_def]
        split_ifs
        · exact (hC 0).1
        · exact (hq 0).1
      · rw [max_def]
        split_ifs
        · exact (hq 0).2
        · exact (hC 0).2
    · exact hC 1
  · fin_cases j
    · exact hq 0
    · cases lowerWall
      · exact ⟨(hq 1).2, (hC 1).1⟩
      · exact ⟨(hC 1).2, (hq 1).1⟩
  · exact hq j

end ContinuousRectangleTilings

