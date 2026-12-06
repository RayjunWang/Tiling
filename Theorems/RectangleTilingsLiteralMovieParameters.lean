import Theorems.RectangleTilingsLiteralCollectorChronology

/-! Movie heights and finite cut counts fixed before spatial clearances. -/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

/-- The actual physical schedule has at most three events per hole.
This middle length supplies one full free collector among those bands. -/
def collectorMiddleBudget (holeCount collectorLength bandWidth gap period : ℕ) : ℕ :=
  (3 * holeCount + 1) * ((collectorLength + bandWidth + 2 * gap + 1) * period)

theorem collectorMiddleBudget_sufficient {ι : Type*} (bands : Finset ι)
    (holeCount collectorLength bandWidth gap period : ℕ) (hCount : bands.card ≤ 3 * holeCount) :
    (bands.card + 1) * ((collectorLength + bandWidth + 2 * gap + 1) * period) ≤
      collectorMiddleBudget holeCount collectorLength bandWidth gap period := by
  exact Nat.mul_le_mul_right _ (Nat.add_le_add_right hCount 1)

theorem collectorMiddleBudget_of_ambient_width {ι : Type*} (bands : Finset ι)
    (holeCount collectorLength bandWidth gap period bottom top : ℕ)
    (outerStart outerFinish : ℤ) (hCount : bands.card ≤ 3 * holeCount)
    (hWide : ((bottom + top + collectorMiddleBudget holeCount collectorLength bandWidth gap period : ℕ) : ℤ) ≤
      outerFinish - outerStart) :
    (((bands.card + 1) * ((collectorLength + bandWidth + 2 * gap + 1) * period) : ℕ) : ℤ) ≤
      (outerFinish - (top : ℤ)) - (outerStart + (bottom : ℤ)) := by
  have hB := Int.ofNat_le.mpr (collectorMiddleBudget_sufficient bands holeCount collectorLength bandWidth gap period hCount)
  simp only [Nat.cast_add] at hWide
  omega

theorem literalMovie_count_of_physical_schedule {start finish : ℤ} {M : ℕ+}
    (C : LiteralMovieChronology start finish M) (eventCount holeCount : ℕ)
    (hEvents : eventCount ≤ 3 * holeCount) (hCells : C.count ≤ 2 * eventCount + 3) :
    C.count ≤ 6 * holeCount + 3 := by omega

/-- The real free-interval phase gives a periodic lower outside movie
and puts the entire upper outside movie, including its final cap, on the
same phase. No periodicity is required of the final cap height. -/
theorem literalFreeInterval_phase_data (M : ℕ+) (start lo : ℤ) (bottom length : ℕ)
    (hBottom : (M : ℕ) ∣ bottom) (hLength : (M : ℕ) ∣ length)
    (hLo : lo ≡ start + (bottom : ℤ) [ZMOD (M : ℤ)]) (hBound : start ≤ lo) :
    (M : ℕ) ∣ (lo - start).toNat ∧
      lo + (length : ℤ) ≡ start [ZMOD (M : ℤ)] ∧
      start + (((lo - start).toNat : ℕ) : ℤ) = lo := by
  have hBZ : (bottom : ℤ) ≡ 0 [ZMOD (M : ℤ)] :=
    Int.modEq_zero_iff_dvd.mpr (by exact_mod_cast hBottom)
  have hLZ : (length : ℤ) ≡ 0 [ZMOD (M : ℤ)] :=
    Int.modEq_zero_iff_dvd.mpr (by exact_mod_cast hLength)
  have hStart : start + (bottom : ℤ) ≡ start [ZMOD (M : ℤ)] := by
    simpa only [add_zero] using (Int.ModEq.refl start).add hBZ
  have hAt : lo ≡ start [ZMOD (M : ℤ)] := hLo.trans hStart
  refine ⟨?_, ?_, ?_⟩
  · apply Int.natCast_dvd_natCast.mp
    rw [Int.toNat_of_nonneg (by omega)]
    exact Int.modEq_iff_dvd.mp hAt.symm
  · simpa only [add_zero] using hAt.add hLZ
  · rw [Int.toNat_of_nonneg (by omega)]
    omega

end ContinuousRectangleTilings
