import Theorems.RectangleTilingsPhaseCapSidePrisms
import Theorems.RectangleTilingsPhaseTransportWindow

/-! Whole boundary-attached footprints across a fixed-depth processor cap. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section

namespace ContinuousRectangleTilings

/-- Keep a footprint whole as it crosses a cap cut. In the central
slab both enclosure endpoints have the common residue. On the outside,
an original boundary contact remains an exact contact. -/
theorem exists_phaseFinger_normalEnclosure {d : ℕ} (A B : HalfOpenLatticeBox d)
    (axis : Fin d) (M : ℕ+) (pad capDepth : ℕ) (lo hi phase : ℤ)
    (hA : A.lower axis ≤ lo) (hB : hi ≤ A.upper axis)
    (hLo : lo ≡ phase [ZMOD (M : ℤ)]) (hHi : hi ≡ phase [ZMOD (M : ℤ)])
    (hCapLo : lo - A.lower axis ≤ (capDepth : ℤ))
    (hCapHi : A.upper axis - hi ≤ (capDepth : ℤ))
    (hInside : B.IsNestedIn A)
    (hWidth : 2 * (capDepth : ℤ) < B.upper axis - B.lower axis)
    (hFreeLo : B.lower axis = A.lower axis ∨
      (capDepth : ℤ) + (pad : ℤ) + (M : ℤ) ≤ B.lower axis - A.lower axis)
    (hFreeHi : B.upper axis = A.upper axis ∨
      (capDepth : ℤ) + (pad : ℤ) + (M : ℤ) ≤ A.upper axis - B.upper axis) :
    ∃ a b : ℤ,
      let E := B.axisSlab axis a b
      let innerLo := max lo a
      let innerHi := min hi b
      B.IsNestedIn E ∧ E.IsNestedIn A ∧
      (a = A.lower axis ↔ B.lower axis = A.lower axis) ∧
      (b = A.upper axis ↔ B.upper axis = A.upper axis) ∧
      (B.lower axis = a ∨ (pad : ℤ) ≤ B.lower axis - a) ∧
      (B.upper axis = b ∨ (pad : ℤ) ≤ b - B.upper axis) ∧
      B.lower axis - a < (pad : ℤ) + (M : ℤ) ∧
      b - B.upper axis < (pad : ℤ) + (M : ℤ) ∧
      innerLo ≡ phase [ZMOD (M : ℤ)] ∧
      innerHi ≡ phase [ZMOD (M : ℤ)] ∧
      B.upper axis - B.lower axis - 2 * (capDepth : ℤ) ≤ innerHi - innerLo ∧
      (a < lo ↔ B.lower axis = A.lower axis ∧ A.lower axis < lo) ∧
      (hi < b ↔ B.upper axis = A.upper axis ∧ hi < A.upper axis) := by
  obtain ⟨l, r, hl, hr, hl₁, hl₂, hr₁, hr₂⟩ :=
    exists_phasePadding_endpoints M M.pos phase (B.lower axis) (B.upper axis) pad
  let a := if B.lower axis = A.lower axis then A.lower axis else l
  let b := if B.upper axis = A.upper axis then A.upper axis else r
  have hM : (0 : ℤ) < (M : ℤ) := by exact_mod_cast M.pos
  have hLower : A.lower axis ≤ a ∧ a ≤ B.lower axis ∧
      (B.lower axis = a ∨ (pad : ℤ) ≤ B.lower axis - a) ∧
      B.lower axis - a < (pad : ℤ) + (M : ℤ) ∧
      (B.lower axis ≠ A.lower axis → lo < a ∧ a ≡ phase [ZMOD (M : ℤ)]) := by
    by_cases h : B.lower axis = A.lower axis
    · simp only [a, if_pos h]
      exact ⟨le_rfl, h.ge, Or.inl h, by omega, fun hn => (hn h).elim⟩
    · have hh := hFreeLo.resolve_left h
      simp only [a, if_neg h]
      exact ⟨by omega, by omega, Or.inr (by omega), by omega, fun _ => ⟨by omega, hl⟩⟩
  have hUpper : B.upper axis ≤ b ∧ b ≤ A.upper axis ∧
      (B.upper axis = b ∨ (pad : ℤ) ≤ b - B.upper axis) ∧
      b - B.upper axis < (pad : ℤ) + (M : ℤ) ∧
      (B.upper axis ≠ A.upper axis → b < hi ∧ b ≡ phase [ZMOD (M : ℤ)]) := by
    by_cases h : B.upper axis = A.upper axis
    · simp only [b, if_pos h]
      exact ⟨h.le, le_rfl, Or.inl h, by omega, fun hn => (hn h).elim⟩
    · have hh := hFreeHi.resolve_left h
      simp only [b, if_neg h]
      exact ⟨by omega, by omega, Or.inr (by omega), by omega, fun _ => ⟨by omega, hr⟩⟩
  have hLowerPhase : max lo a ≡ phase [ZMOD (M : ℤ)] := by
    by_cases h : B.lower axis = A.lower axis
    · simpa [a, h, max_eq_left hA] using hLo
    · rw [max_eq_right (hLower.2.2.2.2 h).1.le]
      exact (hLower.2.2.2.2 h).2
  have hUpperPhase : min hi b ≡ phase [ZMOD (M : ℤ)] := by
    by_cases h : B.upper axis = A.upper axis
    · simpa [b, h, min_eq_left hB] using hHi
    · rw [min_eq_right (hUpper.2.2.2.2 h).1.le]
      exact (hUpper.2.2.2.2 h).2
  have hLowerLoss : max lo a ≤ B.lower axis + (capDepth : ℤ) := by
    have h := (hInside axis).1
    exact max_le (by omega) (by have := hLower.2.1; omega)
  have hUpperLoss : B.upper axis - (capDepth : ℤ) ≤ min hi b := by
    have h := (hInside axis).2.2
    exact le_min (by omega) (by have := hUpper.1; omega)
  refine ⟨a, b, ?_, ?_, ?_, ?_, hLower.2.2.1, hUpper.2.2.1, hLower.2.2.2.1, hUpper.2.2.2.1,
    hLowerPhase, hUpperPhase, by omega, ?_, ?_⟩
  · intro j
    by_cases he : j = axis
    · subst j
      simpa [HalfOpenLatticeBox.axisSlab] using
        And.intro hLower.2.1 (And.intro (hInside axis).2.1 hUpper.1)
    · simpa [HalfOpenLatticeBox.axisSlab, Function.update_of_ne he] using (hInside j).2.1
  · intro j
    by_cases he : j = axis
    · subst j
      have hAB : a < b := by
        have hl := hLower.2.1
        have hu := hUpper.1
        omega
      simpa [HalfOpenLatticeBox.axisSlab] using And.intro hLower.1 (And.intro hAB.le hUpper.2.1)
    · simpa [HalfOpenLatticeBox.axisSlab, Function.update_of_ne he] using hInside j
  · by_cases h : B.lower axis = A.lower axis
    · simp [a, h]
    · have ha := (hLower.2.2.2.2 h).1
      simp only [h, iff_false]
      exact fun ha' => ha.not_ge (ha'.trans_le hA)
  · by_cases h : B.upper axis = A.upper axis
    · simp [b, h]
    · have hb := (hUpper.2.2.2.2 h).1
      simp only [h, iff_false]
      exact fun hb' => hb.not_ge (hB.trans_eq hb'.symm)
  · by_cases h : B.lower axis = A.lower axis
    · simp [a, h]
    · simp only [h, false_and, iff_false]
      exact (hLower.2.2.2.2 h).1.not_gt
  · by_cases h : B.upper axis = A.upper axis
    · simp [b, h]
    · simp only [h, false_and, iff_false]
      exact (hUpper.2.2.2.2 h).1.not_gt

/-- The central part of a whole finger is charge zero on the original
projected palette. Its possibly non-periodic cap part is left intact. -/
theorem TwoAxisCondition.phaseFinger_inner_charge_zero_three {P : Finset (Box 3)}
    (hP : TwoAxisCondition P) (M : ℕ) (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ M)
    (E : HalfOpenLatticeBox 3) (axis : Fin 3) (a b phase : ℤ)
    (hE : ∀ j, E.lower j ≤ E.upper j) (hWidth : a ≤ b)
    (ha : a ≡ phase [ZMOD (M : ℤ)]) (hb : b ≡ phase [ZMOD (M : ℤ)]) :
    finiteRegionCharge P (E.axisSlab axis a b).finsetCells = 0 := by
  have hv : (M : ℤ) ∣ b - a := Int.modEq_iff_dvd.mp (ha.trans hb.symm)
  have hE' : ∀ j, (E.axisSlab axis a b).lower j ≤ (E.axisSlab axis a b).upper j := by
    intro j
    by_cases h : j = axis
    · subst j
      simpa [HalfOpenLatticeBox.axisSlab] using hWidth
    · simpa [HalfOpenLatticeBox.axisSlab, Function.update_of_ne h] using hE j
  exact hP.finiteRegionCharge_periodicSide_three M hM _ hE' axis
    (by simpa [HalfOpenLatticeBox.axisSlab] using hv)

end ContinuousRectangleTilings

