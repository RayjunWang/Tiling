import Theorems.RectangleTilingsProducerSliceShapes
import Theorems.RectangleTilingsCapCornerEscapeChainReadback

/-! The actual two strip cells and far room are one oriented wall-turn
slice. No collar or planar connectivity claim is assumed in this conversion. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section

namespace ContinuousRectangleTilings

open TerminalEscapes SparseDetours

def capEscapeWholeStem (C : HalfOpenLatticeBox 2) (q : Site 2) (wide : ℕ)
    (lowerWall : Bool) : HalfOpenLatticeBox 2 :=
  ⟨![q 0, if lowerWall then C.upper 1 else q 1],
    ![q 0 + wide, if lowerWall then q 1 + wide else C.lower 1]⟩

theorem exists_capEscapeBandSliceShape (A C : HalfOpenLatticeBox 2) (q : Site 2) (wide : ℕ)
    (flip : Fin 2 → Bool) (hWide : 0 < wide)
    (hC : ∀ j, C.lower j < C.upper j)
    (hWall : ∀ j, if flip j then C.upper j = A.upper j else C.lower j = A.lower j)
    (hFar : ∀ j, if flip j then q j + (wide : ℤ) < C.lower j else C.upper j < q j)
    (hInside : ∀ j, A.lower j < q j ∧ q j + (wide : ℤ) < A.upper j) :
    ∃ S : ProducerSliceShape A,
      S.region = (capEscapeWallStrip C (q 0) wide).cells ∪ (capEscapeWholeStem C q wide (!(flip 1))).cells ∧
      (∀ R, R ∈ S.components ↔ R = capEscapeWallStrip C (q 0) wide ∨
        R = capEscapeWholeStem C q wide (!(flip 1))) := by
  classical
  let W := capEscapeWallStrip C (q 0) wide
  let T := capEscapeWholeStem C q wide (!(flip 1))
  let xs := if flip 0 then -(q 0 + (wide : ℤ)) else q 0
  let xe := if flip 0 then -q 0 else q 0 + (wide : ℤ)
  let yt := if flip 1 then -C.lower 1 else C.upper 1
  let ye := if flip 1 then -q 1 else q 1 + (wide : ℤ)
  have hWideZ : (0 : ℤ) < wide := Int.natCast_pos.mpr hWide
  have hW0 := hWall 0
  have hW1 := hWall 1
  have hF0 := hFar 0
  have hF1 := hFar 1
  have hC0 := hC 0
  have hC1 := hC 1
  have hI0 := hInside 0
  have hI1 := hInside 1
  have hWallEq : cornerFlipBox flip W = lowerWallTurnWall (cornerFlipBox flip A) xe yt := by
    change cornerFlipBox flip W =
      ⟨![(cornerFlipBox flip A).lower 0, (cornerFlipBox flip A).lower 1], ![xe, yt]⟩
    apply HalfOpenLatticeBox.ext <;> funext j <;> fin_cases j <;>
      cases hf0 : flip 0 <;> cases hf1 : flip 1 <;>
      simp [W, xe, yt, cornerFlipBox, capEscapeWallStrip,
        hf0, hf1, min_def, max_def] at hW0 hW1 hF0 hF1 ⊢ <;>
      omega
  have hTurnEq : cornerFlipBox flip T = lowerWallTurnStem xs xe yt ye := by
    change cornerFlipBox flip T = ⟨![xs, yt], ![xe, ye]⟩
    apply HalfOpenLatticeBox.ext <;> funext j <;> fin_cases j <;>
      cases hf0 : flip 0 <;> cases hf1 : flip 1 <;>
      simp [T, xs, xe, yt, ye, cornerFlipBox, capEscapeWholeStem, hf0, hf1]
  have hx : (cornerFlipBox flip A).lower 0 < xs := by
    cases hf0 : flip 0 <;> simp [cornerFlipBox, xs, hf0] <;> omega
  have hxx : xs < xe := by
    cases hf0 : flip 0 <;> simp [xs, xe, hf0] <;> omega
  have hX : xe < (cornerFlipBox flip A).upper 0 := by
    cases hf0 : flip 0 <;> simp [cornerFlipBox, xe, hf0] <;> omega
  have hy : (cornerFlipBox flip A).lower 1 < yt := by
    cases hf1 : flip 1 <;> simp [cornerFlipBox, yt, hf1] at hW1 ⊢ <;> omega
  have hyy : yt < ye := by
    cases hf1 : flip 1 <;> simp [yt, ye, hf1] at hF1 ⊢ <;> omega
  have hY : ye < (cornerFlipBox flip A).upper 1 := by
    cases hf1 : flip 1 <;> simp [cornerFlipBox, ye, hf1] <;> omega
  refine ⟨.wallTurn W T flip xs xe yt ye hWallEq hTurnEq hx hxx hX hy hyy hY, rfl, ?_⟩
  intro R
  simp [ProducerSliceShape.components, W, T]

theorem capEscapeWholeStem_union_exact (C : HalfOpenLatticeBox 2) (q : Site 2) (wide : ℕ)
    (lowerWall : Bool) (hTurn : if lowerWall then C.upper 1 ≤ q 1 else q 1 + (wide : ℤ) ≤ C.lower 1) :
    (capEscapeWholeStem C q wide lowerWall).cells =
      (capEscapeTrimmedTurn C q wide lowerWall).cells ∪ (square wide q).cells := by
  have mem (B : HalfOpenLatticeBox 2) (p : Site 2) : p ∈ B.cells ↔
      B.lower 0 ≤ p 0 ∧ p 0 < B.upper 0 ∧ B.lower 1 ≤ p 1 ∧ p 1 < B.upper 1 := by
    constructor
    · intro hp; exact ⟨(hp 0).1, (hp 0).2, (hp 1).1, (hp 1).2⟩
    · rintro ⟨h0, h0', h1, h1'⟩ j; fin_cases j; exact ⟨h0, h0'⟩; exact ⟨h1, h1'⟩
  ext p
  simp only [Set.mem_union, mem]
  have hw : (0 : ℤ) ≤ wide := Int.natCast_nonneg _
  cases lowerWall <;>
    simp [capEscapeWholeStem, capEscapeTrimmedTurn, square] at hTurn ⊢ <;> omega

end ContinuousRectangleTilings
