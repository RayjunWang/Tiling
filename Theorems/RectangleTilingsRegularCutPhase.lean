import Theorems.RectangleTilingsRegularBoxGrid

/-! Coarse clipped grids preserve the original period without matching the coarse period at both ends. -/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

theorem regularIntervalCut_modEq_of_dvd (start : ℤ) (N C k M : ℕ)
    (hN : M ∣ N) (hC : M ∣ C) :
    regularIntervalCut start N C k ≡ start [ZMOD (M : ℤ)] := by
  unfold regularIntervalCut
  split
  · have hd : M ∣ k * C := dvd_mul_of_dvd_right hC k
    have hp : ((k * C : ℕ) : ℤ) ≡ 0 [ZMOD (M : ℤ)] :=
      Int.modEq_zero_iff_dvd.mpr (Int.natCast_dvd_natCast.mpr hd)
    simpa only [add_zero] using (Int.ModEq.refl start).add hp
  · have hp : (N : ℤ) ≡ 0 [ZMOD (M : ℤ)] :=
      Int.modEq_zero_iff_dvd.mpr (Int.natCast_dvd_natCast.mpr hN)
    simpa only [add_zero] using (Int.ModEq.refl start).add hp

theorem regularBoxEnclosure_modEq_axis {d : ℕ} (B : HalfOpenLatticeBox d)
    (axis : Fin d) (M C : ℕ) (lower upper : Fin d → ℕ)
    (hOrder : B.lower axis ≤ B.upper axis) (hC : M ∣ C)
    (hEnd : B.upper axis ≡ B.lower axis [ZMOD (M : ℤ)]) :
    (regularBoxEnclosure B C lower upper).lower axis ≡ B.lower axis [ZMOD (M : ℤ)] ∧
      (regularBoxEnclosure B C lower upper).upper axis ≡ B.lower axis [ZMOD (M : ℤ)] := by
  have hWidth : (M : ℤ) ∣ B.upper axis - B.lower axis := by
    apply Int.modEq_zero_iff_dvd.mp
    simpa only [sub_self] using hEnd.sub (Int.ModEq.refl (B.lower axis))
  have hWidthNat : M ∣ regularBoxWidth B axis := by
    apply Int.natCast_dvd_natCast.mp
    simpa only [regularBoxWidth, Int.toNat_of_nonneg (sub_nonneg.mpr hOrder)] using hWidth
  exact ⟨regularIntervalCut_modEq_of_dvd _ _ _ _ _ hWidthNat hC,
    regularIntervalCut_modEq_of_dvd _ _ _ _ _ hWidthNat hC⟩

end ContinuousRectangleTilings
