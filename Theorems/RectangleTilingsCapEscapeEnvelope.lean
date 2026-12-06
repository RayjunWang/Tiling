import Theorems.RectangleTilingsCapRelayNeighborhoods
import Theorems.RectangleTilingsCapCornerEscapePlacement

/-! Locate the whole corner relay in its original corner neighborhood. -/

set_option autoImplicit false

namespace ContinuousRectangleTilings

open SparseDetours

def capEscapeEnvelope (C : HalfOpenLatticeBox 2) (q : Site 2) (wide : ℕ) : HalfOpenLatticeBox 2 :=
  ⟨fun j => min (C.lower j) (q j), fun j => max (C.upper j) (q j + wide)⟩

theorem capEscapeEnvelope_components (C : HalfOpenLatticeBox 2) (q : Site 2) (wide : ℕ)
    (hC : ∀ j, C.lower j ≤ C.upper j) :
    C.IsNestedIn (capEscapeEnvelope C q wide) ∧
      (capEscapeWallStrip C (q 0) wide).IsNestedIn (capEscapeEnvelope C q wide) ∧
      (capEscapeTurnStrip C q wide).IsNestedIn (capEscapeEnvelope C q wide) ∧
      (square wide q).IsNestedIn (capEscapeEnvelope C q wide) := by
  have hw (j : Fin 2) : q j ≤ q j + (wide : ℤ) :=
    le_add_of_nonneg_right (Int.natCast_nonneg _)
  constructor
  · exact fun j => ⟨min_le_left _ _, hC j, le_max_left _ _⟩
  constructor
  · intro j
    fin_cases j
    · exact ⟨le_rfl, (min_le_left _ _).trans ((hC 0).trans (le_max_left _ _)), le_rfl⟩
    · exact ⟨min_le_left _ _, hC 1, le_max_left _ _⟩
  constructor
  · intro j
    fin_cases j
    · exact ⟨min_le_right _ _, hw 0, le_max_right _ _⟩
    · exact ⟨le_rfl, (min_le_left _ _).trans ((hC 1).trans (le_max_left _ _)), le_rfl⟩
  · exact fun j => ⟨min_le_right _ _, hw j, le_max_right _ _⟩

theorem capEscapeEnvelope_near {A C : HalfOpenLatticeBox 2} {q : Site 2} {wide mesh : ℕ}
    (reach : ℤ) (hr : 0 ≤ reach)
    (hCorner : ∀ j, (C.lower j = A.lower j ∨ C.upper j = A.upper j) ∧
      C.upper j - C.lower j < ((3 * mesh : ℕ) : ℤ))
    (hNear : ∀ j, |q j - C.lower j| ≤ reach) :
    NearSameCapCorner A C (capEscapeEnvelope C q wide) (reach + 3 * (mesh : ℤ) + wide) := by
  intro j
  have hs := (hCorner j).2
  have hq := abs_le.mp (hNear j)
  have hm : (0 : ℤ) ≤ mesh := Int.natCast_nonneg _
  have hw : (0 : ℤ) ≤ wide := Int.natCast_nonneg _
  push_cast at hs
  dsimp only [capEscapeEnvelope]
  split_ifs with h
  · apply max_le <;> omega
  · have he := (hCorner j).1.resolve_left h
    apply le_min <;> omega

theorem capEscape_turnGap_of_corner {A B C : HalfOpenLatticeBox 2} {q : Site 2}
    {wide mesh margin fat : ℕ}
    (hB : B.IsNestedIn A)
    (hCorner : ∀ j, (C.lower j = A.lower j ∨ C.upper j = A.upper j) ∧
      C.upper j - C.lower j < ((3 * mesh : ℕ) : ℤ))
    (hMargin : 3 * mesh + fat ≤ margin)
    (hq : ∀ j, B.lower j + (margin : ℤ) ≤ q j ∧ q j + (wide : ℤ) + margin ≤ B.upper j) :
    if decide (C.lower 1 = A.lower 1) then C.upper 1 + (fat : ℤ) ≤ q 1
      else q 1 + (wide : ℤ) + (fat : ℤ) ≤ C.lower 1 := by
  have hc := (hCorner 1).2
  have hm : ((3 * mesh + fat : ℕ) : ℤ) ≤ margin := Int.ofNat_le.mpr hMargin
  have hb := hB 1
  have hq := hq 1
  push_cast at hc hm
  by_cases h : C.lower 1 = A.lower 1
  · simp only [h, decide_true, if_true]
    omega
  · simp only [h, decide_false, Bool.false_eq_true, if_false]
    have he := (hCorner 1).1.resolve_left h
    omega

end ContinuousRectangleTilings

