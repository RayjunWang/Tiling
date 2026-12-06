import Theorems.RectangleTilingsSpacedPeriodicEnclosures
import Theorems.RectangleTilingsTwoPeriodicCapAnnulus

/-! A stationary neutral long box may have an early-size normal gap to
an ambient wall. Fill that gap to the literal wall before the common
late roster. The two periodic transverse lengths stay fixed. -/

set_option autoImplicit false
set_option maxHeartbeats 3000000

noncomputable section

namespace ContinuousRectangleTilings

namespace HalfOpenLatticeBox

def capNeutralNormalClamp (B X : HalfOpenLatticeBox 3) (normal : Fin 3) (reach : ℕ) :
    HalfOpenLatticeBox 3 where
  lower j := if j = normal ∧ X.lower j - B.lower j < (reach : ℤ) then B.lower j else X.lower j
  upper j := if j = normal ∧ B.upper j - X.upper j < (reach : ℤ) then B.upper j else X.upper j

theorem capNeutralNormalClamp_transverse (B X : HalfOpenLatticeBox 3) (normal j : Fin 3) (reach : ℕ)
    (h : j ≠ normal) : (B.capNeutralNormalClamp X normal reach).lower j = X.lower j ∧
      (B.capNeutralNormalClamp X normal reach).upper j = X.upper j := by
  simp [capNeutralNormalClamp, h]

theorem capNeutralNormalClamp_nested {B X : HalfOpenLatticeBox 3} (h : X.IsNestedIn B)
    (normal : Fin 3) (reach : ℕ) : X.IsNestedIn (B.capNeutralNormalClamp X normal reach) ∧
      (B.capNeutralNormalClamp X normal reach).IsNestedIn B := by
  constructor <;> intro j <;> have hn := h j <;> simp only [capNeutralNormalClamp] <;>
    split <;> split <;> omega

theorem capNeutralNormalClamp_normal (B X : HalfOpenLatticeBox 3) (normal : Fin 3) (reach : ℕ) :
    let F := B.capNeutralNormalClamp X normal reach
    (F.lower normal = B.lower normal ∨ (reach : ℤ) ≤ F.lower normal - B.lower normal) ∧
      (F.upper normal = B.upper normal ∨ (reach : ℤ) ≤ B.upper normal - F.upper normal) := by
  dsimp only [capNeutralNormalClamp]
  constructor <;> split
  · exact Or.inl rfl
  · exact Or.inr (by omega)
  · exact Or.inl rfl
  · exact Or.inr (by omega)

theorem capNeutralNormalClamp_pad (B X : HalfOpenLatticeBox 3) (normal : Fin 3) (reach cutoff : ℕ)
    (h : (X.lower normal = B.lower normal ∨ (cutoff : ℤ) ≤ X.lower normal - B.lower normal) ∧
      (X.upper normal = B.upper normal ∨ (cutoff : ℤ) ≤ B.upper normal - X.upper normal)) :
    ∀ j f, let c := annularGridInterval (B.capNeutralNormalClamp X normal reach) X j (some f)
      c.2 - c.1 = 0 ∨ (cutoff : ℤ) ≤ c.2 - c.1 := by
  intro j f
  rcases eq_or_ne j normal with rfl | hj
  · cases f <;> simp only [annularGridInterval, capNeutralNormalClamp, true_and] <;> split
    · exact h.1.imp_left (by omega)
    · exact Or.inl (sub_self _)
    · exact h.2.imp_left (by omega)
    · exact Or.inl (sub_self _)
  · have he := B.capNeutralNormalClamp_transverse X normal j reach hj
    cases f <;> simp [annularGridInterval, he.1, he.2]

theorem capNeutralNormalClamp_separation_growth (B X F : HalfOpenLatticeBox 3)
    (normal : Fin 3) (reach : ℕ)
    (hLow : ∀ j, (B.capNeutralNormalClamp X normal reach).lower j = B.lower j → F.lower j = B.lower j)
    (hHigh : ∀ j, (B.capNeutralNormalClamp X normal reach).upper j = B.upper j → F.upper j = B.upper j)
    (hGrow : ∀ j, let G := B.capNeutralNormalClamp X normal reach
      G.lower j - F.lower j ≤ (reach : ℤ) ∧ F.upper j - G.upper j ≤ (reach : ℤ)) :
    ∀ j, X.lower j - F.lower j ≤ (reach : ℤ) ∧ F.upper j - X.upper j ≤ (reach : ℤ) := by
  intro j
  have hs := hGrow j
  constructor
  · by_cases hc : j = normal ∧ X.lower j - B.lower j < (reach : ℤ)
    · rw [hLow j (by simp only [capNeutralNormalClamp, if_pos hc])]
      exact hc.2.le
    · simpa only [capNeutralNormalClamp, if_neg hc] using hs.1
  · by_cases hc : j = normal ∧ B.upper j - X.upper j < (reach : ℤ)
    · rw [hHigh j (by simp only [capNeutralNormalClamp, if_pos hc])]
      exact hc.2.le
    · simpa only [capNeutralNormalClamp, if_neg hc] using hs.2

end HalfOpenLatticeBox

end ContinuousRectangleTilings
