import Theorems.RectangleTilingsPeriodicRoomLiteralGuards
import Theorems.RectangleTilingsActualTwoSidedCombRegistry

/-! Allocate the common late compartment before selecting distinct actual cap rooms. -/
set_option autoImplicit false
set_option maxHeartbeats 3200000
noncomputable section

namespace ContinuousRectangleTilings

open RectilinearNetworkSkeleton

/-- One actual periodic, protected workspace provides enough choices for
all private array rooms. The obstacle registry may contain long rods
because only one bounded coordinate is used for each obstacle. -/
theorem exists_actualCohortArrayCompartment {O : Type}
    (B : HalfOpenLatticeBox 3) (obstacles : Finset O) (box : O → HalfOpenLatticeBox 3)
    (mesh : ℕ+) (fat roomMargin labelBudget cohorts obstacleWidth gap : ℕ)
    (hFat : fat ≤ mesh)
    (hPos : ∀ p ∈ obstacles, ∀ j, (box p).lower j ≤ (box p).upper j)
    (hShort : ∀ p ∈ obstacles, ∃ j, (box p).upper j - (box p).lower j ≤ (obstacleWidth : ℤ)) :
    let rim := 5 * (mesh : ℕ)
    let width := (2 * (roomMargin + 1) + 4 * (cohorts + labelBudget + 3)) * (mesh : ℕ)
    (∀ j, ((((obstacles.card + 1) * ((width + obstacleWidth + 2 * gap + 1) * (mesh : ℕ)) : ℕ)) : ℤ) +
      2 * (rim : ℤ) ≤ B.upper j - B.lower j) →
    ∃ R : HalfOpenLatticeBox 3,
      R.IsNestedIn B ∧
      (∀ j, B.lower j + (fat : ℤ) + gridPitch mesh ≤ R.lower j ∧
        R.upper j + (fat : ℤ) + gridPitch mesh ≤ B.upper j) ∧
      (∀ j, 2 * (roomMargin : ℤ) + (((cohorts : ℤ) + labelBudget + 3) * gridPitch mesh) ≤
        R.upper j - R.lower j) ∧
      (∀ j, R.lower j ≡ B.lower j [ZMOD ((mesh : ℕ) : ℤ)] ∧
        R.upper j ≡ B.lower j [ZMOD ((mesh : ℕ) : ℤ)]) ∧
      (∀ p ∈ obstacles, R.SeparatedBy (box p) (gap : ℤ)) := by
  intro rim width hWide
  have hW : 0 < width := by
    dsimp only [width]
    have h := mesh.pos
    positivity
  have hDvd : (mesh : ℕ) ∣ width := dvd_mul_left _ _
  obtain ⟨R, hR, hSize, hPhase, hClear⟩ :=
    exists_periodicRoom_avoiding_shortSides B obstacles box mesh (fun _ => width) obstacleWidth rim gap
      (fun _ => ⟨hW, hDvd⟩) hPos hShort hWide
  have hRim : ((fat : ℤ) + gridPitch mesh) ≤ (rim : ℤ) := by
    have hh := Int.ofNat_le.mpr hFat
    simp only [rim, gridPitch, Nat.cast_mul, Nat.cast_ofNat]
    omega
  refine ⟨R, ?_, ?_, ?_, ?_, hClear⟩
  · intro j
    have h := hR j
    have hw := hSize j
    have hn := Int.natCast_nonneg rim
    have hm := Int.natCast_nonneg width
    omega
  · intro j
    have hj := hR j
    omega
  · intro j
    rw [hSize]
    have h₁ : (1 : ℤ) ≤ mesh := Int.ofNat_le.mpr mesh.pos
    have hn : (0 : ℤ) ≤ roomMargin := Int.natCast_nonneg _
    have hMul := mul_le_mul_of_nonneg_left h₁ (show (0 : ℤ) ≤ 2 * ((roomMargin : ℤ) + 1) by omega)
    simp only [width, gridPitch, Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one]
    nlinarith
  · intro j
    have hRBase : B.lower j + (rim : ℤ) ≡ B.lower j [ZMOD ((mesh : ℕ) : ℤ)] := by
      apply Int.modEq_iff_dvd.mpr
      have h : ((mesh : ℕ) : ℤ) ∣ (rim : ℤ) := by
        exact_mod_cast (show (mesh : ℕ) ∣ rim from dvd_mul_left _ _)
      simpa [show B.lower j - (B.lower j + (rim : ℤ)) = -(rim : ℤ) by ring] using h.neg_right
    have hl := (hPhase j).trans hRBase
    have hu : R.upper j ≡ R.lower j [ZMOD ((mesh : ℕ) : ℤ)] := by
      apply Int.modEq_iff_dvd.mpr
      have h : ((mesh : ℕ) : ℤ) ∣ (width : ℤ) := by exact_mod_cast hDvd
      rw [show R.lower j - R.upper j = -(width : ℤ) by have hx := hSize j; omega]
      exact h.neg_right
    exact ⟨hl, hu.trans hl⟩

end ContinuousRectangleTilings

