import Theorems.RectangleTilingsSingleHoleContraction
import Theorems.RectangleTilingsExactRegionStretch
import Theorems.RectangleTilingsProjectedPositiveLift

/-! Stretching a bounded physical cross-section adds at most its
original width to any literal outgoing fragment. -/

set_option autoImplicit false
set_option maxHeartbeats 2300000

noncomputable section

namespace ContinuousRectangleTilings

theorem stretchedLatticeBox_extrudedBox (i : Fin 4) (φ : Fin 3 → ℤ → ℤ)
    (start : ℤ) (length : ℕ) (B : HalfOpenLatticeBox 3) :
    stretchedLatticeBox (Fin.insertNth (α := fun _ : Fin 4 => ℤ → ℤ) i id φ)
      (extrudedBox i start length B) = extrudedBox i start length (stretchedLatticeBox φ B) := by
  apply HalfOpenLatticeBox.ext <;> funext j <;>
    obtain he | ⟨k, rfl⟩ := Fin.eq_self_or_eq_succAbove i j
  · subst j
    simp [stretchedLatticeBox, extrudedBox_normal_lower]
  · simp [stretchedLatticeBox, extrudedBox_transverse_lower]
  · subst j
    simp [stretchedLatticeBox, extrudedBox_normal_upper]
  · simp [stretchedLatticeBox, extrudedBox_transverse_upper]

theorem intervalLength_le_of_strictMono (φ : ℤ → ℤ) (hφ : StrictMono φ) {a b : ℤ} (hab : a ≤ b) :
    b - a ≤ φ b - φ a := by
  apply Int.leInduction (m := a) (motive := fun u _ => u - a ≤ φ u - φ a) ?_ ?_ b hab
  · simp
  · intro u _ ih
    have h := hφ (show u < u + 1 by omega)
    omega

end ContinuousRectangleTilings

namespace ContinuousRectangleTilings.SingleHoleContraction

theorem displacement_bounds {d M minimum : ℕ} {A B : HalfOpenLatticeBox d}
    (C : SingleHoleContraction M minimum A B) (j : Fin d) (t : ℤ) :
    0 ≤ C.stretch j t - t ∧
      C.stretch j t - t ≤ B.upper j - C.hole.upper j := by
  have hLower (x : ℤ) (hx : C.hole.lower j ≤ x) :
      0 ≤ C.stretch j x - x := by
    have h := intervalLength_le_of_strictMono _ (C.increasing j) hx
    rw [C.below j _ le_rfl] at h
    omega
  have hUpper (x : ℤ) (hx : x ≤ C.hole.upper j) :
      C.stretch j x - x ≤ B.upper j - C.hole.upper j := by
    have h := intervalLength_le_of_strictMono _ (C.increasing j) hx
    rw [C.above j _ le_rfl] at h
    omega
  constructor
  · by_cases ht : C.hole.lower j ≤ t
    · exact hLower t ht
    · rw [C.below j _ (le_of_not_ge ht), sub_self]
  · by_cases ht : t ≤ C.hole.upper j
    · exact hUpper t ht
    · rw [C.above j _ (le_of_not_ge ht)]
      omega

theorem stretched_width_le_original {d M minimum : ℕ} {A B : HalfOpenLatticeBox d}
    (C : SingleHoleContraction M minimum A B) (j : Fin d) (a b : ℤ) :
    C.stretch j b - C.stretch j a ≤ b - a + (B.upper j - B.lower j) := by
  have hLo := (C.displacement_bounds j a).1
  have hHi := (C.displacement_bounds j b).2
  have hF : C.hole.lower j = B.lower j := by
    have h := congrArg (fun X : HalfOpenLatticeBox d => X.lower j) C.physical_exact
    change C.stretch j (C.hole.lower j) = B.lower j at h
    rwa [C.below j _ le_rfl] at h
  have hW := (C.hole_width j).1
  omega

end ContinuousRectangleTilings.SingleHoleContraction