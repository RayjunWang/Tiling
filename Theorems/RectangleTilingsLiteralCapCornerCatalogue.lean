import Theorems.RectangleTilingsLiteralProducerCatalogue

/-! A literal cap corner and the actual selected q margin determine its
orientation and all strict wall-turn inequalities. No reflection flag is
chosen by the caller. -/

set_option autoImplicit false
set_option maxHeartbeats 700000
noncomputable section

namespace ContinuousRectangleTilings

open TerminalEscapes SparseDetours
open scoped Classical

def capCornerFlip (A C : HalfOpenLatticeBox 2) : Fin 2 → Bool :=
  fun j => decide (C.lower j ≠ A.lower j)

@[simp] theorem capCornerFlip_lowerWall (A C : HalfOpenLatticeBox 2) (j : Fin 2) :
    (!(capCornerFlip A C j)) = decide (C.lower j = A.lower j) := by
  simp [capCornerFlip]

theorem capCornerFlip_wall (A C : HalfOpenLatticeBox 2)
    (hCorner : ∀ j, C.lower j = A.lower j ∨ C.upper j = A.upper j) :
    ∀ j, if capCornerFlip A C j then C.upper j = A.upper j else C.lower j = A.lower j := by
  intro j
  by_cases h : C.lower j = A.lower j
  · simp [capCornerFlip, h]
  · simpa [capCornerFlip, h] using (hCorner j).resolve_left h

theorem capCornerFlip_far (A B C : HalfOpenLatticeBox 2) (q : Site 2)
    (mesh wide margin : ℕ) (hB : B.IsNestedIn A)
    (hCorner : ∀ j, C.lower j = A.lower j ∨ C.upper j = A.upper j)
    (hWidth : ∀ j, C.upper j - C.lower j < ((3 * mesh : ℕ) : ℤ))
    (hMargin : 3 * mesh ≤ margin)
    (hQ : ∀ j, B.lower j + (margin : ℤ) ≤ q j ∧ q j + (wide : ℤ) + margin ≤ B.upper j) :
    ∀ j, if capCornerFlip A C j then q j + (wide : ℤ) < C.lower j else C.upper j < q j := by
  intro j
  have hb := hB j
  have hw := hWidth j
  have hq := hQ j
  have hm : ((3 * mesh : ℕ) : ℤ) ≤ margin := Int.ofNat_le.mpr hMargin
  by_cases h : C.lower j = A.lower j
  · simp [capCornerFlip, h]
    omega
  · have hu := (hCorner j).resolve_left h
    simp [capCornerFlip, h]
    omega

def literalCapCornerProducer (A B C : HalfOpenLatticeBox 2) (q : Site 2) (cut z : ℤ)
    (mesh height wide lead margin : ℕ) (upper : Bool)
    (hMesh : 0 < mesh) (hWide : 0 < wide) (hB : B.IsNestedIn A)
    (hC : ∀ j, C.lower j < C.upper j) (hNestC : C.IsNestedIn A)
    (hCorner : ∀ j, C.lower j = A.lower j ∨ C.upper j = A.upper j)
    (hWidth : ∀ j, C.upper j - C.lower j < ((3 * mesh : ℕ) : ℤ))
    (hMargin : 3 * mesh ≤ margin)
    (hQ : ∀ j, B.lower j + (margin : ℤ) ≤ q j ∧ q j + (wide : ℤ) + margin ≤ B.upper j) :
    LiteralProducer A :=
  .cap C q cut z height wide lead upper (capCornerFlip A C) hWide hC hNestC
    (capCornerFlip_wall A C hCorner)
    (capCornerFlip_far A B C q mesh wide margin hB hCorner hWidth hMargin hQ)
    (by
      have hm : (0 : ℤ) < margin := Int.natCast_pos.mpr (by omega)
      intro j
      have hb := hB j
      have hq := hQ j
      exact ⟨by omega, by omega⟩)

theorem literalCapCornerProducer_cells (A B C : HalfOpenLatticeBox 2) (q : Site 2) (cut z : ℤ)
    (mesh height wide lead margin : ℕ) (upper : Bool)
    (hMesh : 0 < mesh) (hWide : 0 < wide) (hB : B.IsNestedIn A)
    (hC : ∀ j, C.lower j < C.upper j) (hNestC : C.IsNestedIn A)
    (hCorner : ∀ j, C.lower j = A.lower j ∨ C.upper j = A.upper j)
    (hWidth : ∀ j, C.upper j - C.lower j < ((3 * mesh : ℕ) : ℤ))
    (hMargin : 3 * mesh ≤ margin)
    (hQ : ∀ j, B.lower j + (margin : ℤ) ≤ q j ∧ q j + (wide : ℤ) + margin ≤ B.upper j) :
    (literalCapCornerProducer A B C q cut z mesh height wide lead margin upper hMesh hWide hB hC hNestC
      hCorner hWidth hMargin hQ).cells =
      Finset.univ.biUnion (fun v => (capEscapeLeadCell C q cut z height wide lead upper
        (decide (C.lower 1 = A.lower 1)) v).finsetCells) := by
  change (Finset.univ.biUnion fun v => (capEscapeLeadCell C q cut z height wide lead upper
    (!(capCornerFlip A C 1)) v).finsetCells) = _
  rw [capCornerFlip_lowerWall]

end ContinuousRectangleTilings
