import Theorems.RectangleTilingsForeignPeriodicPadding
import Theorems.RectangleTilingsDirectionalAdmissibility

/-! Put a positive periodic collar on a side with room, including
a carrier that lies against the other ambient wall. -/

set_option autoImplicit false
set_option maxHeartbeats 900000

namespace ContinuousRectangleTilings

theorem TwoAxisCondition.exists_periodicCarrier_either_padding_floor_four
    {P : Finset (Box 4)} (hP : TwoAxisCondition P) (M : ℕ+)
    (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)) :
    ∃ C : ℕ, ∀ (A B : HalfOpenLatticeBox 4) (axis : Fin 4) (extra : ℕ),
      B.IsNestedIn A →
      (∀ j ≠ axis, (C : ℤ) ≤ B.upper j - B.lower j) →
      (∃ p q : Fin 4, p ≠ q ∧ p ≠ axis ∧ q ≠ axis ∧
        (M : ℤ) ∣ B.upper p - B.lower p ∧ (M : ℤ) ∣ B.upper q - B.lower q) →
      (((C + extra + (M : ℕ) : ℕ) : ℤ) ≤ A.upper axis - B.upper axis ∨
        ((C + extra + (M : ℕ) : ℕ) : ℤ) ≤ B.lower axis - A.lower axis) →
      ∃ E : HalfOpenLatticeBox 4, E.IsNestedIn A ∧ B.IsNestedIn E ∧
        (M : ℤ) ∣ E.upper axis - E.lower axis ∧
        (extra : ℤ) ≤ (E.upper axis - E.lower axis) - (B.upper axis - B.lower axis) ∧
        (∀ j ≠ axis, E.lower j = B.lower j ∧ E.upper j = B.upper j) ∧
        (∀ j, B.lower j - E.lower j < ((C + extra + (M : ℕ) : ℕ) : ℤ) ∧
          E.upper j - B.upper j < ((C + extra + (M : ℕ) : ℕ) : ℤ)) ∧
        FiniteRegionTiling P (E.finsetCells \ B.finsetCells) := by
  obtain ⟨C, fill⟩ := hP.exists_periodicCarrier_side_padding_floor_four M hM
  refine ⟨C, ?_⟩
  intro A B axis extra hB hLarge hPeriods hGap
  let cap := C + extra + (M : ℕ)
  have hCap : (0 : ℤ) < (cap : ℤ) := by
    apply Int.ofNat_lt.mpr
    exact M.pos.trans_le (Nat.le_add_left _ _)
  rcases hGap with hUpper | hLower
  · obtain ⟨hi, hn, he, hp, hg, hu, ht⟩ := fill A B axis extra hB hLarge hPeriods hUpper
    let E := B.axisSlab axis (B.lower axis) hi
    have hSame (j : Fin 4) (hj : j ≠ axis) : E.lower j = B.lower j ∧ E.upper j = B.upper j := by
      simp only [E, HalfOpenLatticeBox.axisSlab, Function.update_of_ne hj, and_self]
    refine ⟨E, hn, he, ?_, ?_, hSame, ?_, ht⟩
    · simpa only [E, HalfOpenLatticeBox.axisSlab, Function.update_self] using hp
    · simp only [E, HalfOpenLatticeBox.axisSlab, Function.update_self]
      change (extra : ℤ) ≤ hi - B.upper axis at hg
      omega
    · intro j
      by_cases hj : j = axis
      · subst j
        simp only [E, HalfOpenLatticeBox.axisSlab, Function.update_self, sub_self]
        exact ⟨hCap, hu⟩
      · obtain ⟨hl, hh⟩ := hSame j hj
        rw [hl, hh, sub_self, sub_self]
        exact ⟨hCap, hCap⟩
  · let A' := A.reflect axis 0
    let B' := B.reflect axis 0
    have hB' := hB.axisReflect axis 0
    have hLarge' (j : Fin 4) (hj : j ≠ axis) : (C : ℤ) ≤ B'.upper j - B'.lower j := by
      rw [HalfOpenLatticeBox.reflect_width_eq]
      exact hLarge j hj
    have hPeriods' : ∃ p q : Fin 4, p ≠ q ∧ p ≠ axis ∧ q ≠ axis ∧
        (M : ℤ) ∣ B'.upper p - B'.lower p ∧ (M : ℤ) ∣ B'.upper q - B'.lower q := by
      obtain ⟨p, q, hpq, hp, hq, hp₀, hq₀⟩ := hPeriods
      exact ⟨p, q, hpq, hp, hq, by rwa [HalfOpenLatticeBox.reflect_width_eq],
        by rwa [HalfOpenLatticeBox.reflect_width_eq]⟩
    have hGap' : (cap : ℤ) ≤ A'.upper axis - B'.upper axis := by
      simp only [A', B', HalfOpenLatticeBox.reflect, Function.update_self]
      change (cap : ℤ) ≤ B.lower axis - A.lower axis at hLower
      omega
    obtain ⟨hi, hn, he, hp, hg, hu, ht⟩ := fill A' B' axis extra hB' hLarge' hPeriods' hGap'
    let E' := B'.axisSlab axis (B'.lower axis) hi
    let E := E'.reflect axis 0
    have hReflectB : B'.reflect axis 0 = B := HalfOpenLatticeBox.axisReflection_involutive (d := 4) axis 0 B
    have hReflectA : A'.reflect axis 0 = A := HalfOpenLatticeBox.axisReflection_involutive (d := 4) axis 0 A
    have hEA : E.IsNestedIn A := by
      have h := (show E'.IsNestedIn A' from hn).axisReflect axis 0
      rwa [hReflectA] at h
    have hBE : B.IsNestedIn E := by
      have h := (show B'.IsNestedIn E' from he).axisReflect axis 0
      rwa [hReflectB] at h
    have hSame (j : Fin 4) (hj : j ≠ axis) : E.lower j = B.lower j ∧ E.upper j = B.upper j := by
      simp only [E, E', B', HalfOpenLatticeBox.reflect, HalfOpenLatticeBox.axisSlab, Function.update_of_ne hj, and_self]
    have hT := (show FiniteRegionTiling P (E'.finsetCells \ B'.finsetCells) from ht).reflect axis 0
    rw [reflectRegion_sdiff, reflectRegion_box, reflectRegion_box, hReflectB] at hT
    refine ⟨E, hEA, hBE, ?_, ?_, hSame, ?_, hT⟩
    · rw [HalfOpenLatticeBox.reflect_width_eq]
      simpa only [E', HalfOpenLatticeBox.axisSlab, Function.update_self] using hp
    · rw [HalfOpenLatticeBox.reflect_width_eq]
      simp only [E', HalfOpenLatticeBox.axisSlab, Function.update_self, B', HalfOpenLatticeBox.reflect]
      simp only [B', HalfOpenLatticeBox.reflect, Function.update_self] at hg
      omega
    · intro j
      by_cases hj : j = axis
      · subst j
        simp only [E, E', B', HalfOpenLatticeBox.reflect, HalfOpenLatticeBox.axisSlab, Function.update_self]
        simp only [B', HalfOpenLatticeBox.reflect, Function.update_self] at hu
        change hi - (0 - B.lower axis) < (cap : ℤ) at hu
        constructor <;> omega
      · obtain ⟨hl, hh⟩ := hSame j hj
        rw [hl, hh, sub_self, sub_self]
        exact ⟨hCap, hCap⟩

end ContinuousRectangleTilings
