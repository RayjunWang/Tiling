import Theorems.RectangleTilingsCapLeadSliceClassification

/-! The actual cap relay slice is empty, a rectangle, or one oriented
wall-turn. Its collar components retain their exact active literal boxes. -/

set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section

namespace ContinuousRectangleTilings

open TerminalEscapes SparseDetours
open scoped Classical

def optionalProducerRegion {A : HalfOpenLatticeBox 2}
    (S : Option (ProducerSliceShape A)) : Set (Site 2) := S.elim ∅ ProducerSliceShape.region

def optionalProducerComponents {A : HalfOpenLatticeBox 2}
    (S : Option (ProducerSliceShape A)) : Finset (HalfOpenLatticeBox 2) :=
  S.elim ∅ ProducerSliceShape.components

def capEscapeTopologyComponentAt (C : HalfOpenLatticeBox 2) (q : Site 2) (cut z : ℤ)
    (height wide lead : ℕ) (upper lowerWall : Bool) (t : ℤ) (R : HalfOpenLatticeBox 2) : Prop :=
  (R = C ∧ capEscapeColumnActive cut z height upper t) ∨
  (R = capEscapeWallStrip C (q 0) wide ∧ z ≤ t ∧ t < z + (height : ℤ)) ∨
  (R = capEscapeWholeStem C q wide lowerWall ∧ z ≤ t ∧ t < z + (height : ℤ)) ∨
  (R = square wide q ∧ capEscapeLeadActive z height lead upper t)

theorem exists_capEscapeLeadSliceShape (A C : HalfOpenLatticeBox 2) (q : Site 2) (cut z : ℤ)
    (height wide lead : ℕ) (upper : Bool) (flip : Fin 2 → Bool) (t : ℤ)
    (hWide : 0 < wide) (hC : ∀ j, C.lower j < C.upper j)
    (hNestC : C.IsNestedIn A)
    (hWall : ∀ j, if flip j then C.upper j = A.upper j else C.lower j = A.lower j)
    (hFar : ∀ j, if flip j then q j + (wide : ℤ) < C.lower j else C.upper j < q j)
    (hInside : ∀ j, A.lower j < q j ∧ q j + (wide : ℤ) < A.upper j) :
    ∃ S : Option (ProducerSliceShape A),
      capEscapeLeadSlice C q cut z height wide lead upper (!(flip 1)) t = optionalProducerRegion S ∧
      ∀ R ∈ optionalProducerComponents S,
        capEscapeTopologyComponentAt C q cut z height wide lead upper (!(flip 1)) t R := by
  have hWideZ : (0 : ℤ) < wide := Int.natCast_pos.mpr hWide
  have hNonspanC : TwoNonspanningCoordinates A C := by
    refine ⟨0, 1, by decide, ?_, ?_⟩
    · have hf := hFar 0
      have hi := hInside 0
      cases h : flip 0 <;> simp [h] at hf <;> omega
    · have hf := hFar 1
      have hi := hInside 1
      cases h : flip 1 <;> simp [h] at hf <;> omega
  have hNestQ : (square wide q).IsNestedIn A := by
    intro j
    change A.lower j ≤ q j ∧ q j ≤ q j + (wide : ℤ) ∧ q j + (wide : ℤ) ≤ A.upper j
    exact ⟨(hInside j).1.le, by omega, (hInside j).2.le⟩
  have hPosQ : ∀ j, (square wide q).lower j < (square wide q).upper j := by
    intro j
    change q j < q j + (wide : ℤ)
    omega
  have hNonspanQ : TwoNonspanningCoordinates A (square wide q) :=
    ⟨0, 1, by decide, Or.inl (hInside 0).1, Or.inl (hInside 1).1⟩
  by_cases hBand : z ≤ t ∧ t < z + (height : ℤ)
  · obtain ⟨S, hRegion, hComp⟩ := exists_capEscapeBandSliceShape A C q wide flip hWide hC hWall hFar hInside
    refine ⟨some S, ?_, ?_⟩
    · change _ = S.region
      rw [capEscapeLeadSlice_at_band C q cut z height wide lead upper (!(flip 1)) t hBand, hRegion]
      have hf := hFar 1
      cases h : flip 1 <;> simp [h] at hf ⊢ <;> omega
    · intro R hR
      change R ∈ S.components at hR
      rcases (hComp R).mp hR with rfl | rfl
      · exact Or.inr (Or.inl ⟨rfl, hBand⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨rfl, hBand⟩))
  · rw [capEscapeLeadSlice_outside_band C q cut z height wide lead upper (!(flip 1)) t hBand]
    by_cases hColumn : capEscapeColumnActive cut z height upper t
    · let S : ProducerSliceShape A := .rectangle C hNestC hC hNonspanC
      refine ⟨some S, by simp [hColumn, optionalProducerRegion, S, ProducerSliceShape.region], ?_⟩
      intro R hR
      have hEq : R = C := by simpa [optionalProducerComponents, S, ProducerSliceShape.components] using hR
      exact Or.inl ⟨hEq, hColumn⟩
    · by_cases hLead : capEscapeLeadActive z height lead upper t
      · let S : ProducerSliceShape A := .rectangle (square wide q) hNestQ hPosQ hNonspanQ
        refine ⟨some S, by simp [hColumn, hLead, optionalProducerRegion, S, ProducerSliceShape.region], ?_⟩
        intro R hR
        have hEq : R = square wide q := by simpa [optionalProducerComponents, S, ProducerSliceShape.components] using hR
        exact Or.inr (Or.inr (Or.inr ⟨hEq, hLead⟩))
      · exact ⟨none, by simp [hColumn, hLead, optionalProducerRegion], by simp [optionalProducerComponents]⟩

end ContinuousRectangleTilings
