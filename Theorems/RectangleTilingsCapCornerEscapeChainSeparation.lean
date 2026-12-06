import Theorems.RectangleTilingsCapCornerEscapeChain
import Theorems.RectangleTilingsPrivateCapProducerGeometry

/-! Exact cap/body/outgoing-layer separation for the actual four cells.
All claims use their literal normal endpoints, including both orientations. -/

set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section

namespace ContinuousRectangleTilings

open TerminalEscapes SparseDetours

theorem capEscapeChainCell_normal_bounds (C : HalfOpenLatticeBox 2) (q : Site 2) (cut z : ℤ)
    (height wide : ℕ) (upper lowerWall : Bool)
    (hDirection : if upper then z + (height : ℤ) ≤ cut else cut ≤ z) :
    ∀ v, (if upper then z else cut) ≤ (capEscapeChainCell C q cut z height wide upper lowerWall v).lower 0 ∧
      (capEscapeChainCell C q cut z height wide upper lowerWall v).upper 0 ≤
        (if upper then cut else z + (height : ℤ)) := by
  have hh : (0 : ℤ) ≤ height := Int.natCast_nonneg _
  intro v
  fin_cases v <;> cases upper <;>
    simp [capEscapeChainCell, capEscapeInitialColumn, tailPrismBox] at hDirection ⊢ <;> omega

theorem capEscapeChain_body_disjoint_cap (C : HalfOpenLatticeBox 2) (q : Site 2) (cut z : ℤ)
    (height wide capHeight : ℕ) (upper lowerWall : Bool)
    (hDirection : if upper then z + (height : ℤ) ≤ cut else cut ≤ z) :
    Disjoint (Finset.univ.biUnion fun v =>
      (capEscapeChainCell C q cut z height wide upper lowerWall v).finsetCells)
      (inwardCapPrism cut capHeight (!upper) C).finsetCells := by
  classical
  apply Finset.disjoint_left.mpr
  intro u hu hc
  obtain ⟨v, _, hv⟩ := Finset.mem_biUnion.mp hu
  have hb := capEscapeChainCell_normal_bounds C q cut z height wide upper lowerWall hDirection v
  have hv0 := ((capEscapeChainCell C q cut z height wide upper lowerWall v).mem_finsetCells_iff u).mp hv 0
  have hc0 := ((inwardCapPrism cut capHeight (!upper) C).mem_finsetCells_iff u).mp hc 0
  cases upper <;> simp [inwardCapPrism, tailPrismBox] at hb hc0 <;> omega

theorem capEscapeChain_body_disjoint_farLayer (C : HalfOpenLatticeBox 2) (q : Site 2) (cut z : ℤ)
    (height wide outputHeight : ℕ) (upper lowerWall : Bool)
    (hDirection : if upper then z + (height : ℤ) ≤ cut else cut ≤ z) :
    Disjoint (Finset.univ.biUnion fun v =>
      (capEscapeChainCell C q cut z height wide upper lowerWall v).finsetCells)
      ((capEscapeChainCell C q cut z height wide upper lowerWall 3).farLayerBox 0 upper outputHeight).finsetCells := by
  classical
  apply Finset.disjoint_left.mpr
  intro u hu hf
  obtain ⟨v, _, hv⟩ := Finset.mem_biUnion.mp hu
  have hb := capEscapeChainCell_normal_bounds C q cut z height wide upper lowerWall hDirection v
  have hv0 := ((capEscapeChainCell C q cut z height wide upper lowerWall v).mem_finsetCells_iff u).mp hv 0
  have hf0 := (((capEscapeChainCell C q cut z height wide upper lowerWall 3).farLayerBox 0 upper outputHeight).mem_finsetCells_iff u).mp hf 0
  cases upper <;> simp only [Bool.false_eq_true, if_false, if_true] at hb
  all_goals simp [capEscapeChainCell, HalfOpenLatticeBox.farLayerBox,
    HalfOpenLatticeBox.axisSlab, tailPrismBox] at hf0
  all_goals omega

theorem capEscapeChain_cap_disjoint_farLayer (C : HalfOpenLatticeBox 2) (q : Site 2) (cut z : ℤ)
    (height wide capHeight outputHeight : ℕ) (upper lowerWall : Bool)
    (hDirection : if upper then z + (height : ℤ) ≤ cut else cut ≤ z) :
    Disjoint (inwardCapPrism cut capHeight (!upper) C).finsetCells
      ((capEscapeChainCell C q cut z height wide upper lowerWall 3).farLayerBox 0 upper outputHeight).finsetCells := by
  classical
  apply Finset.disjoint_left.mpr
  intro u hc hf
  have hc0 := ((inwardCapPrism cut capHeight (!upper) C).mem_finsetCells_iff u).mp hc 0
  have hf0 := (((capEscapeChainCell C q cut z height wide upper lowerWall 3).farLayerBox 0 upper outputHeight).mem_finsetCells_iff u).mp hf 0
  have hh : (0 : ℤ) ≤ height := Int.natCast_nonneg _
  cases upper <;> simp [inwardCapPrism, capEscapeChainCell, HalfOpenLatticeBox.farLayerBox,
    HalfOpenLatticeBox.axisSlab, tailPrismBox] at hDirection hc0 hf0 <;> omega

end ContinuousRectangleTilings
