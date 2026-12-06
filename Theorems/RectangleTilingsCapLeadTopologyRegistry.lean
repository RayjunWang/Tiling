import Theorems.RectangleTilingsCapLeadSliceShapes

/-! A cap relay has a finite rod registry for its derived slice collars.
The whole stem replaces the two touching turn/room rectangles only for
topology; the literal positive relay remains unchanged. -/

set_option autoImplicit false
set_option maxHeartbeats 600000
noncomputable section

namespace ContinuousRectangleTilings

open TerminalEscapes SparseDetours
open scoped Classical

def capEscapeTopologyCell (C : HalfOpenLatticeBox 2) (q : Site 2) (cut z : ℤ)
    (height wide lead : ℕ) (upper lowerWall : Bool) : Fin 4 → HalfOpenLatticeBox 3 :=
  ![capEscapeInitialColumn C cut z height upper,
    tailPrismBox z height (capEscapeWallStrip C (q 0) wide),
    tailPrismBox z height (capEscapeWholeStem C q wide lowerWall),
    capEscapeLeadTail q z height wide lead upper]

theorem capEscapeTopologyComponentAt_iff (C : HalfOpenLatticeBox 2) (q : Site 2) (cut z : ℤ)
    (height wide lead : ℕ) (upper lowerWall : Bool) (t : ℤ) (R : HalfOpenLatticeBox 2) :
    capEscapeTopologyComponentAt C q cut z height wide lead upper lowerWall t R ↔
      ∃ v : Fin 4, R = RodPrivateColumns.transverse
        (capEscapeTopologyCell C q cut z height wide lead upper lowerWall v) ∧
        (capEscapeTopologyCell C q cut z height wide lead upper lowerWall v).lower 0 ≤ t ∧
        t < (capEscapeTopologyCell C q cut z height wide lead upper lowerWall v).upper 0 := by
  constructor
  · rintro (⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩)
    · refine ⟨0, rfl, ?_⟩
      cases upper <;> exact h
    · exact ⟨1, rfl, h⟩
    · exact ⟨2, rfl, h⟩
    · refine ⟨3, rfl, ?_⟩
      rcases capEscapeLeadTail_endpoints q z height wide lead upper with ⟨hl, hu, _⟩
      change (capEscapeLeadTail q z height wide lead upper).lower 0 ≤ t ∧
        t < (capEscapeLeadTail q z height wide lead upper).upper 0
      rw [hl, hu]
      exact h
  · rintro ⟨v, rfl, hl, hu⟩
    fin_cases v
    · apply Or.inl
      refine ⟨rfl, ?_⟩
      cases upper <;> exact ⟨hl, hu⟩
    · exact Or.inr (Or.inl ⟨rfl, hl, hu⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨rfl, hl, hu⟩))
    · apply Or.inr ∘ Or.inr ∘ Or.inr
      refine ⟨rfl, ?_⟩
      change (capEscapeLeadTail q z height wide lead upper).lower 0 ≤ t at hl
      change t < (capEscapeLeadTail q z height wide lead upper).upper 0 at hu
      rcases capEscapeLeadTail_endpoints q z height wide lead upper with ⟨hlo, hup, _⟩
      rw [hlo] at hl
      rw [hup] at hu
      exact ⟨hl, hu⟩

theorem exists_capEscapeLeadSliceShape_registered (A C : HalfOpenLatticeBox 2) (q : Site 2)
    (cut z : ℤ) (height wide lead : ℕ) (upper : Bool) (flip : Fin 2 → Bool) (t : ℤ)
    (hWide : 0 < wide) (hC : ∀ j, C.lower j < C.upper j) (hNestC : C.IsNestedIn A)
    (hWall : ∀ j, if flip j then C.upper j = A.upper j else C.lower j = A.lower j)
    (hFar : ∀ j, if flip j then q j + (wide : ℤ) < C.lower j else C.upper j < q j)
    (hInside : ∀ j, A.lower j < q j ∧ q j + (wide : ℤ) < A.upper j) :
    ∃ S : Option (ProducerSliceShape A),
      capEscapeLeadSlice C q cut z height wide lead upper (!(flip 1)) t = optionalProducerRegion S ∧
      ∀ R ∈ optionalProducerComponents S, ∃ v : Fin 4,
        R = RodPrivateColumns.transverse (capEscapeTopologyCell C q cut z height wide lead upper (!(flip 1)) v) ∧
        (capEscapeTopologyCell C q cut z height wide lead upper (!(flip 1)) v).lower 0 ≤ t ∧
        t < (capEscapeTopologyCell C q cut z height wide lead upper (!(flip 1)) v).upper 0 := by
  obtain ⟨S, hS, hComponents⟩ := exists_capEscapeLeadSliceShape A C q cut z height wide lead upper flip t
    hWide hC hNestC hWall hFar hInside
  exact ⟨S, hS, fun R hR => (capEscapeTopologyComponentAt_iff C q cut z height wide lead upper (!(flip 1)) t R).mp
    (hComponents R hR)⟩

end ContinuousRectangleTilings
