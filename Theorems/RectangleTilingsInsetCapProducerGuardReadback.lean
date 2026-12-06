import Theorems.RectangleTilingsInsetLiteralCapPartition
import Theorems.RectangleTilingsLiteralCapCornerCatalogue
import Theorems.RectangleTilingsCapRelayNeighborhoods

/-! Read the literal cap partition's corner geometry and active-clear
field directly into the native/cap guard package, including empty caps. -/

set_option autoImplicit false
set_option maxHeartbeats 850000
noncomputable section

namespace ContinuousRectangleTilings

open SparseDetours
open scoped Classical

variable {ι : Type} {P : Finset (Box 3)} {A : HalfOpenLatticeBox 3} {B : HalfOpenLatticeBox 2}
  {I : Finset ι} {R : ι → HalfOpenLatticeBox 3} {phase : Site 2} {mesh : ℕ}
  {cut : ℤ} {capHeight : ℕ} {upper : Bool}

def InsetLiteralCapPartition.cornerProducer
    (S : InsetLiteralCapPartition P (tailLatticeBox A) B I R phase mesh cut capHeight upper)
    (C : ↥S.corners) (q : Site 2) (z : ℤ) (height wide lead margin : ℕ)
    (hMesh : 0 < mesh) (hWide : 0 < wide) (hB : B.IsNestedIn (tailLatticeBox A))
    (hMargin : 3 * mesh ≤ margin)
    (hQ : ∀ j, B.lower j + (margin : ℤ) ≤ q j ∧ q j + (wide : ℤ) + margin ≤ B.upper j) :
    LiteralProducer (tailLatticeBox A) :=
  literalCapCornerProducer (tailLatticeBox A) B C.val q cut z mesh height wide lead margin upper hMesh hWide hB
    (fun j => sub_pos.mp ((Int.natCast_pos.mpr hMesh).trans_le ((S.corner_data C.val C.property).2.1 j).2.1))
    (S.corner_data C.val C.property).2.2
    (fun j => ((S.corner_data C.val C.property).2.1 j).1)
    (fun j => ((S.corner_data C.val C.property).2.1 j).2.2) hMargin hQ

theorem InsetLiteralCapPartition.cornerProducer_cells
    (S : InsetLiteralCapPartition P (tailLatticeBox A) B I R phase mesh cut capHeight upper)
    (C : ↥S.corners) (q : Site 2) (z : ℤ) (height wide lead margin : ℕ)
    (hMesh : 0 < mesh) (hWide : 0 < wide) (hB : B.IsNestedIn (tailLatticeBox A))
    (hMargin : 3 * mesh ≤ margin)
    (hQ : ∀ j, B.lower j + (margin : ℤ) ≤ q j ∧ q j + (wide : ℤ) + margin ≤ B.upper j) :
    (S.cornerProducer C q z height wide lead margin hMesh hWide hB hMargin hQ).cells =
      Finset.univ.biUnion (fun v => (capEscapeLeadCell C.val q cut z height wide lead upper
        (decide (C.val.lower 1 = A.lower 2)) v).finsetCells) := by
  exact literalCapCornerProducer_cells _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hQ

theorem InsetLiteralCapPartition.cornerProducer_registry
    (S : InsetLiteralCapPartition P (tailLatticeBox A) B I R phase mesh cut capHeight upper)
    (C : ↥S.corners) (q : Site 2) (z : ℤ) (height wide lead margin : ℕ)
    (hMesh : 0 < mesh) (hWide : 0 < wide) (hB : B.IsNestedIn (tailLatticeBox A))
    (hMargin : 3 * mesh ≤ margin)
    (hQ : ∀ j, B.lower j + (margin : ℤ) ≤ q j ∧ q j + (wide : ℤ) + margin ≤ B.upper j) :
    (S.cornerProducer C q z height wide lead margin hMesh hWide hB hMargin hQ).registry =
      Finset.univ.image (capEscapeTopologyCell C.val q cut z height wide lead upper
        (decide (C.val.lower 1 = A.lower 2))) := by
  change Finset.univ.image (capEscapeTopologyCell C.val q cut z height wide lead upper
    (!(capCornerFlip (tailLatticeBox A) C.val 1))) = _
  rw [capCornerFlip_lowerWall]
  rfl

theorem InsetLiteralCapPartition.native_guard_alternative
    (S : InsetLiteralCapPartition P (tailLatticeBox A) B I R phase mesh cut capHeight upper)
    (C : ↥S.corners) (envelope : HalfOpenLatticeBox 2) (r : ι) (hr : r ∈ I) (hMesh : 0 < mesh)
    (reservedLo reservedHi reach bandReach normalMargin guard seedDepth : ℤ)
    (hCap : inwardCapPrism cut capHeight (!upper) (tailLatticeBox A) =
      if upper then A.axisSlab 0 cut (A.upper 0) else A.axisSlab 0 (A.lower 0) cut)
    (hNest : (R r).IsNestedIn A) (hPositive : ∀ j, (R r).lower j < (R r).upper j)
    (hNear : NearSameCapCorner (tailLatticeBox A) C.val envelope reach)
    (hLateralWalls : ∀ j : Fin 2,
      ((R r).lower j.succ = A.lower j.succ ∨ A.lower j.succ + reach + guard ≤ (R r).lower j.succ) ∧
      ((R r).upper j.succ = A.upper j.succ ∨ (R r).upper j.succ + guard + reach ≤ A.upper j.succ))
    (hNormalWalls :
      ((R r).lower 0 = A.lower 0 ∨ A.lower 0 + normalMargin ≤ (R r).lower 0) ∧
      ((R r).upper 0 = A.upper 0 ∨ (R r).upper 0 + normalMargin ≤ A.upper 0))
    (hNearBand : if upper then A.upper 0 - bandReach ≤ reservedLo else reservedHi ≤ A.lower 0 + bandReach)
    (hMargin : bandReach + guard + seedDepth ≤ normalMargin)
    (hShape : ((R r).upper 0 ≤ (inwardCapPrism cut capHeight (!upper) (tailLatticeBox A)).lower 0 ∨
        (inwardCapPrism cut capHeight (!upper) (tailLatticeBox A)).upper 0 ≤ (R r).lower 0) ∨
      (R r).lower 0 ≤ (inwardCapPrism cut capHeight (!upper) (tailLatticeBox A)).lower 0 ∧
        (inwardCapPrism cut capHeight (!upper) (tailLatticeBox A)).upper 0 ≤ (R r).upper 0) :
    envelope.SeparatedBy (tailLatticeBox (R r)) guard ∨
      reservedHi + guard + seedDepth ≤ (R r).lower 0 ∨
      (R r).upper 0 + guard + seedDepth ≤ reservedLo := by
  let cap := inwardCapPrism cut capHeight (!upper) (tailLatticeBox A)
  have hLo : cap.lower 0 = if upper then cut else A.lower 0 := by
    dsimp only [cap]
    rw [hCap]
    cases upper <;> simp [HalfOpenLatticeBox.axisSlab]
  have hHi : cap.upper 0 = if upper then A.upper 0 else cut := by
    dsimp only [cap]
    rw [hCap]
    cases upper <;> simp [HalfOpenLatticeBox.axisSlab]
  by_cases hActive : (R r).lower 0 ≤ cap.lower 0 ∧ cap.upper 0 ≤ (R r).upper 0
  · have hData := S.corner_data C.val C.property
    exact Or.inl (nearSameCapCorner_separated_of_uncovered reach guard (fun j => (hData.2.1 j).1)
      (fun j => sub_pos.mp ((Int.natCast_pos.mpr hMesh).trans_le (hData.2.1 j).2.1))
      (fun j => hPositive j.succ) hNear hLateralWalls (S.active_clear C.val C.property r hr hActive.1 hActive.2))
  · have hApart := hShape.resolve_right hActive
    dsimp only [cap] at hLo hHi hActive
    have hn := hNest 0
    have hp := hPositive 0
    cases upper
    · simp only [Bool.false_eq_true, if_false] at hLo hHi hNearBand
      have hLow : A.lower 0 + normalMargin ≤ (R r).lower 0 := by
        rcases hNormalWalls.1 with he | he
        · exfalso
          apply hActive
          rcases hApart with hd | hd
          · exfalso; omega
          · exact ⟨by omega, by omega⟩
        · exact he
      exact Or.inr (Or.inl (by omega))
    · simp only [if_true] at hLo hHi hNearBand
      have hUp : (R r).upper 0 + normalMargin ≤ A.upper 0 := by
        rcases hNormalWalls.2 with he | he
        · exfalso
          apply hActive
          rcases hApart with hd | hd
          · exact ⟨by omega, by omega⟩
          · exfalso; omega
        · exact he
      exact Or.inr (Or.inr (by omega))

end ContinuousRectangleTilings
