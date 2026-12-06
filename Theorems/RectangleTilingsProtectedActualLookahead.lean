import Theorems.RectangleTilingsCapLookaheadBox
import Theorems.RectangleTilingsRunCapCollarBox

/-! Place the cap's temporary reserve around the whole actual neighboring workspace. -/

set_option autoImplicit false

noncomputable section

namespace ContinuousRectangleTilings

open StationaryColumnCollar

theorem exists_periodic_capLookahead_of_actual_guard
    (A F guard : HalfOpenLatticeBox 3) (M : ℕ+) (reach pad margin bound : ℕ)
    (hF : F.IsNestedIn A) (hGuard : guard.IsNestedIn A)
    (hGrow : ∀ j, F.lower j - guard.lower j ≤ (reach : ℤ) ∧
      guard.upper j - F.upper j ≤ (reach : ℤ))
    (hWidth : ∀ j, F.upper j - F.lower j ≤ (bound : ℤ))
    (hRoom : ∀ j, (bound : ℤ) < A.upper j - A.lower j)
    (hBoundary : ∀ j,
      (F.lower j = A.lower j ∨ ((reach + pad + (M : ℕ) + margin : ℕ) : ℤ) ≤ F.lower j - A.lower j) ∧
      (F.upper j = A.upper j ∨ ((reach + pad + (M : ℕ) + margin : ℕ) : ℤ) ≤ A.upper j - F.upper j)) :
    ∃ E : HalfOpenLatticeBox 3, guard.IsNestedIn E ∧ E.IsNestedIn A ∧
      (∀ j, (M : ℤ) ∣ E.upper j - E.lower j) ∧
      (∀ j, ((reach + pad : ℕ) : ℤ) ≤ E.upper j - E.lower j ∧
        E.upper j - E.lower j ≤ ((bound + 2 * (reach + pad) + (M : ℕ) : ℕ) : ℤ)) ∧
      (∀ j, (E.lower j = A.lower j ∨ (margin : ℤ) ≤ E.lower j - A.lower j) ∧
        (E.upper j = A.upper j ∨ (margin : ℤ) ≤ A.upper j - E.upper j)) ∧
      (∀ j, F.lower j - E.lower j ≤ ((bound + 2 * (reach + pad) + (M : ℕ) : ℕ) : ℤ) ∧
        E.upper j - F.upper j ≤ ((bound + 2 * (reach + pad) + (M : ℕ) : ℕ) : ℤ)) ∧
      (∀ Q : HalfOpenLatticeBox 3, Q.IsNestedIn A → (∀ j, Q.lower j < Q.upper j) →
        Q.SeparatedBy E 0 → Q.SeparatedBy guard (pad : ℤ)) := by
  let C := ambientColumnCollar A F (reach + pad)
  obtain ⟨E, hCE, hEA, hP, hWide, hWall⟩ := exists_periodic_lookaheadBox A F M (reach + pad)
    margin bound hF hWidth hRoom hBoundary
  have hGrowGuard (j : Fin 3) :
      (E.lower j = A.lower j ∨ (pad : ℤ) ≤ guard.lower j - E.lower j) ∧
      (E.upper j = A.upper j ∨ (pad : ℤ) ≤ E.upper j - guard.upper j) := by
    have hh := hCE j
    have h := hGrow j
    constructor
    · by_cases e : F.lower j = A.lower j
      · exact Or.inl ((hWall j).1.resolve_right (fun hn => hn.1 e)).1
      · have he : C.lower j = F.lower j - ((reach + pad : ℕ) : ℤ) := by
          simp only [C, ambientColumnCollar, e, if_false]
        change E.lower j ≤ C.lower j ∧ _ at hh
        push_cast at he
        exact Or.inr (by omega)
    · by_cases e : F.upper j = A.upper j
      · exact Or.inl ((hWall j).2.resolve_right (fun hn => hn.1 e)).1
      · have he : C.upper j = F.upper j + ((reach + pad : ℕ) : ℤ) := by
          simp only [C, ambientColumnCollar, e, if_false]
        change E.lower j ≤ C.lower j ∧ C.lower j ≤ C.upper j ∧ C.upper j ≤ E.upper j at hh
        push_cast at he
        exact Or.inr (by omega)
  have hNe (j : Fin 3) : F.lower j ≠ A.lower j ∨ F.upper j ≠ A.upper j := by
    have h := hWidth j
    have hh := hRoom j
    by_contra hn
    push Not at hn
    omega
  have hCF (j : Fin 3) : C.lower j ≤ F.lower j ∧ F.upper j ≤ C.upper j := by
    have h : (0 : ℤ) ≤ ((reach + pad : ℕ) : ℤ) := by positivity
    unfold C ambientColumnCollar
    simp only
    split <;> split <;> omega
  refine ⟨E, ?_, hEA, hP, ?_, (fun j => ⟨(hWall j).1.imp And.left And.right,
    (hWall j).2.imp And.left And.right⟩), ?_, ?_⟩
  · intro j
    obtain ⟨hl, hu⟩ := hGrowGuard j
    have hg := hGuard j
    have hPos := Int.natCast_nonneg pad
    rcases hl with hl | hl <;> rcases hu with hu | hu <;> omega
  · intro j
    have hC := hCE j
    change E.lower j ≤ C.lower j ∧ C.lower j ≤ C.upper j ∧ C.upper j ≤ E.upper j at hC
    have hF := hF j
    obtain ⟨hl, hu⟩ := hCF j
    rcases hNe j with h | h
    · have e : C.lower j = F.lower j - ((reach + pad : ℕ) : ℤ) := by simp [C, ambientColumnCollar, h]
      exact ⟨by omega, hWide j⟩
    · have e : C.upper j = F.upper j + ((reach + pad : ℕ) : ℤ) := by simp [C, ambientColumnCollar, h]
      exact ⟨by omega, hWide j⟩
  · intro j
    have h := (hF j).2.1
    have hw := hWide j
    have he := hCE j
    change E.lower j ≤ C.lower j ∧ C.lower j ≤ C.upper j ∧ C.upper j ≤ E.upper j at he
    have hh := hCF j
    omega
  · intro Q hQ hPos hSep
    exact hSep.protected_runCapCollar hQ hPos hGrowGuard

end ContinuousRectangleTilings

