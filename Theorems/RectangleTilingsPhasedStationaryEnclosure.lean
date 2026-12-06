import Theorems.RectangleTilingsRegularStationaryPlacement
import Theorems.RectangleTilingsPositiveAnnulus

/-! A common coarse endpoint phase for native geometry and stationary rods. -/
set_option autoImplicit false
set_option maxHeartbeats 2600000
noncomputable section

namespace ContinuousRectangleTilings

/-- Round both literal ends outward onto a prescribed phase. Physical
wall contacts remain literal even when the chosen phase misses that wall. -/
theorem exists_phaseControlledEnclosure (B R : HalfOpenLatticeBox 3)
    (phase : Site 3) (C fat : ℕ) (hC : 0 < C) (hFat : fat ≤ C)
    (hNest : R.IsNestedIn B) (hPos : ∀ j, R.lower j < R.upper j)
    (hLower : ∀ j, R.lower j = B.lower j ∨ 4 * (C : ℤ) ≤ R.lower j - B.lower j)
    (hUpper : ∀ j, R.upper j = B.upper j ∨ 4 * (C : ℤ) ≤ B.upper j - R.upper j) :
    ∃ E : HalfOpenLatticeBox 3,
      R.IsNestedIn E ∧ E.IsNestedIn B ∧
      (∀ j, IsCoarseAtlasCut B phase C fat j (E.lower j) ∧ IsCoarseAtlasCut B phase C fat j (E.upper j)) ∧
      (∀ j, (R.lower j = B.lower j ∧ E.lower j = R.lower j ∨ (C : ℤ) ≤ R.lower j - E.lower j) ∧
        (R.upper j = B.upper j ∧ E.upper j = R.upper j ∨ (C : ℤ) ≤ E.upper j - R.upper j) ∧
        E.upper j - R.upper j ≤ 2 * (C : ℤ) ∧ R.lower j - E.lower j ≤ 2 * (C : ℤ)) := by
  let lo (j : Fin 3) := if R.lower j = B.lower j then R.lower j else
    phase j - roundUpMultiple C (phase j - (R.lower j - (C : ℤ)))
  let hi (j : Fin 3) := if R.upper j = B.upper j then R.upper j else
    phase j + roundUpMultiple C (R.upper j + (C : ℤ) - phase j)
  let E : HalfOpenLatticeBox 3 := ⟨lo, hi⟩
  have hC' : (0 : ℤ) < C := Int.natCast_pos.mpr hC
  have hf : (fat : ℤ) ≤ C := Int.ofNat_le.mpr hFat
  have hLo (j : Fin 3) :
      B.lower j ≤ lo j ∧ lo j ≤ R.lower j ∧ R.lower j - lo j ≤ 2 * (C : ℤ) ∧
      (R.lower j = B.lower j ∧ lo j = R.lower j ∨ (C : ℤ) ≤ R.lower j - lo j) ∧
      IsCoarseAtlasCut B phase C fat j (lo j) := by
    by_cases h : R.lower j = B.lower j
    · rw [show lo j = R.lower j from if_pos h]
      exact ⟨h.ge, le_rfl, by omega, Or.inl ⟨h, rfl⟩, Or.inl h⟩
    · rw [show lo j = phase j - roundUpMultiple C (phase j - (R.lower j - (C : ℤ))) from if_neg h]
      obtain ⟨hm, hl, hu⟩ := roundUpMultiple_spec hC (phase j - (R.lower j - (C : ℤ)))
      have hh := (hLower j).resolve_left h
      have hRaw := hNest j
      refine ⟨by omega, by omega, by omega, Or.inr (by omega), Or.inr (Or.inr ⟨?_, by omega, by omega⟩)⟩
      apply Int.modEq_iff_dvd.mpr
      simpa only [sub_sub_cancel] using hm
  have hHi (j : Fin 3) :
      hi j ≤ B.upper j ∧ R.upper j ≤ hi j ∧ hi j - R.upper j ≤ 2 * (C : ℤ) ∧
      (R.upper j = B.upper j ∧ hi j = R.upper j ∨ (C : ℤ) ≤ hi j - R.upper j) ∧
      IsCoarseAtlasCut B phase C fat j (hi j) := by
    by_cases h : R.upper j = B.upper j
    · rw [show hi j = R.upper j from if_pos h]
      exact ⟨h.le, le_rfl, by omega, Or.inl ⟨h, rfl⟩, Or.inr (Or.inl h)⟩
    · rw [show hi j = phase j + roundUpMultiple C (R.upper j + (C : ℤ) - phase j) from if_neg h]
      obtain ⟨hm, hl, hu⟩ := roundUpMultiple_spec hC (R.upper j + (C : ℤ) - phase j)
      have hh := (hUpper j).resolve_left h
      have hRaw := hNest j
      refine ⟨by omega, by omega, by omega, Or.inr (by omega), Or.inr (Or.inr ⟨?_, by omega, by omega⟩)⟩
      apply Int.modEq_iff_dvd.mpr
      rw [show phase j - (phase j + roundUpMultiple C (R.upper j + (C : ℤ) - phase j)) =
        -roundUpMultiple C (R.upper j + (C : ℤ) - phase j) by ring]
      exact dvd_neg.mpr hm
  exact ⟨E, fun j => ⟨(hLo j).2.1, (hPos j).le, (hHi j).2.1⟩,
    fun j => ⟨(hLo j).1, (hLo j).2.1.trans ((hPos j).le.trans (hHi j).2.1), (hHi j).1⟩,
    fun j => ⟨(hLo j).2.2.2.2, (hHi j).2.2.2.2⟩,
    fun j => ⟨(hLo j).2.2.2.1, (hHi j).2.2.2.1, (hHi j).2.2.1, (hLo j).2.2.1⟩⟩

end ContinuousRectangleTilings
