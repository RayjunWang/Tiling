import Theorems.RectangleTilingsCapWallTurnSliceShape
import Theorems.RectangleTilingsCapCornerLeadTail
import Theorems.RectangleTilingsRegisteredRibSliceExterior

/-! Exact height-by-height readback of the literal cap relay with its
extended last receiver. The touching strip, turn, and room constitute one
oriented wall-turn; the initial column and outgoing lead are rectangles. -/

set_option autoImplicit false
set_option maxHeartbeats 750000
noncomputable section

namespace ContinuousRectangleTilings

open TerminalEscapes SparseDetours
open scoped Classical

def capEscapeColumnActive (cut z : ℤ) (height : ℕ) (upper : Bool) (t : ℤ) : Prop :=
  if upper then z + (height : ℤ) ≤ t ∧ t < cut else cut ≤ t ∧ t < z

def capEscapeLeadActive (z : ℤ) (height lead : ℕ) (upper : Bool) (t : ℤ) : Prop :=
  (if upper then z - (lead : ℤ) else z) ≤ t ∧
    t < (if upper then z + (height : ℤ) else z + (height : ℤ) + lead)

def capEscapeLeadSlice (C : HalfOpenLatticeBox 2) (q : Site 2) (cut z : ℤ)
    (height wide lead : ℕ) (upper lowerWall : Bool) (t : ℤ) : Set (Site 2) :=
  {p | ∃ v : Fin 4, liftSite t p ∈
    (capEscapeLeadCell C q cut z height wide lead upper lowerWall v).finsetCells}

theorem capEscapeLeadSlice_union (C : HalfOpenLatticeBox 2) (q : Site 2) (cut z : ℤ)
    (height wide lead : ℕ) (upper lowerWall : Bool) (t : ℤ) :
    capEscapeLeadSlice C q cut z height wide lead upper lowerWall t =
      (if capEscapeColumnActive cut z height upper t then C.cells else ∅) ∪
      (if z ≤ t ∧ t < z + (height : ℤ) then
        (capEscapeWallStrip C (q 0) wide).cells ∪ (capEscapeTrimmedTurn C q wide lowerWall).cells else ∅) ∪
      (if capEscapeLeadActive z height lead upper t then (square wide q).cells else ∅) := by
  classical
  ext p
  have ex4 (P : Fin 4 → Prop) : (∃ v, P v) ↔ P 0 ∨ P 1 ∨ P 2 ∨ P 3 := by
    constructor
    · rintro ⟨v, hv⟩; fin_cases v <;> tauto
    · rintro (h | h | h | h)
      · exact ⟨0, h⟩
      · exact ⟨1, h⟩
      · exact ⟨2, h⟩
      · exact ⟨3, h⟩
  have h0 : liftSite t p ∈ (capEscapeLeadCell C q cut z height wide lead upper lowerWall 0).finsetCells ↔
      capEscapeColumnActive cut z height upper t ∧ p ∈ C.cells := by
    change liftSite t p ∈ (capEscapeInitialColumn C cut z height upper).finsetCells ↔ _
    rw [mem_liftSite_box]
    cases upper <;> change (_ ∧ _ ∧ _) ↔ ((_ ∧ _) ∧ _) <;> exact and_assoc.symm
  have h1 : liftSite t p ∈ (capEscapeLeadCell C q cut z height wide lead upper lowerWall 1).finsetCells ↔
      (z ≤ t ∧ t < z + (height : ℤ)) ∧ p ∈ (capEscapeWallStrip C (q 0) wide).cells := by
    change liftSite t p ∈ (tailPrismBox z height (capEscapeWallStrip C (q 0) wide)).finsetCells ↔ _
    rw [mem_liftSite_box]
    change (z ≤ t ∧ t < z + (height : ℤ) ∧ p ∈ (capEscapeWallStrip C (q 0) wide).cells) ↔ _
    exact and_assoc.symm
  have h2 : liftSite t p ∈ (capEscapeLeadCell C q cut z height wide lead upper lowerWall 2).finsetCells ↔
      (z ≤ t ∧ t < z + (height : ℤ)) ∧ p ∈ (capEscapeTrimmedTurn C q wide lowerWall).cells := by
    change liftSite t p ∈ (tailPrismBox z height (capEscapeTrimmedTurn C q wide lowerWall)).finsetCells ↔ _
    rw [mem_liftSite_box]
    change (z ≤ t ∧ t < z + (height : ℤ) ∧ p ∈ (capEscapeTrimmedTurn C q wide lowerWall).cells) ↔ _
    exact and_assoc.symm
  have h3 : liftSite t p ∈ (capEscapeLeadCell C q cut z height wide lead upper lowerWall 3).finsetCells ↔
      capEscapeLeadActive z height lead upper t ∧ p ∈ (square wide q).cells := by
    change liftSite t p ∈ (capEscapeLeadTail q z height wide lead upper).finsetCells ↔ _
    rw [mem_liftSite_box]
    rcases capEscapeLeadTail_endpoints q z height wide lead upper with ⟨hl, hu, _⟩
    rw [hl, hu]
    change _ ↔ (_ ∧ _) ∧ _
    exact and_assoc.symm
  change (∃ v, _) ↔ _
  rw [ex4, h0, h1, h2, h3]
  clear h0 h1 h2 h3 ex4
  split_ifs <;> simp_all only [Set.mem_union, Set.mem_empty_iff_false] <;> tauto

theorem capEscapeLeadSlice_at_band (C : HalfOpenLatticeBox 2) (q : Site 2) (cut z : ℤ)
    (height wide lead : ℕ) (upper lowerWall : Bool) (t : ℤ)
    (hBand : z ≤ t ∧ t < z + (height : ℤ))
    (hTurn : if lowerWall then C.upper 1 ≤ q 1 else q 1 + (wide : ℤ) ≤ C.lower 1) :
    capEscapeLeadSlice C q cut z height wide lead upper lowerWall t =
      (capEscapeWallStrip C (q 0) wide).cells ∪ (capEscapeWholeStem C q wide lowerWall).cells := by
  have hNotColumn : ¬capEscapeColumnActive cut z height upper t := by
    cases upper <;> simp [capEscapeColumnActive] <;> omega
  have hLead : capEscapeLeadActive z height lead upper t := by
    have hl : (0 : ℤ) ≤ lead := Int.natCast_nonneg _
    cases upper <;> simp [capEscapeLeadActive] <;> omega
  rw [capEscapeLeadSlice_union, if_neg hNotColumn, if_pos hBand, if_pos hLead,
    capEscapeWholeStem_union_exact C q wide lowerWall hTurn]
  ext p
  simp only [Set.mem_union, Set.mem_empty_iff_false]
  tauto

theorem capEscapeLeadSlice_outside_band (C : HalfOpenLatticeBox 2) (q : Site 2) (cut z : ℤ)
    (height wide lead : ℕ) (upper lowerWall : Bool) (t : ℤ)
    (hBand : ¬(z ≤ t ∧ t < z + (height : ℤ))) :
    capEscapeLeadSlice C q cut z height wide lead upper lowerWall t =
      if capEscapeColumnActive cut z height upper t then C.cells
      else if capEscapeLeadActive z height lead upper t then (square wide q).cells else ∅ := by
  have hExclusive : ¬(capEscapeColumnActive cut z height upper t ∧ capEscapeLeadActive z height lead upper t) := by
    cases upper <;> simp [capEscapeColumnActive, capEscapeLeadActive] <;> omega
  rw [capEscapeLeadSlice_union, if_neg hBand]
  split_ifs <;> simp_all

end ContinuousRectangleTilings
