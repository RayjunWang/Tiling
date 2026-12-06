import Theorems.RectangleTilingsBilateralMachineProcessor
import Theorems.RectangleTilingsUniformRunRecodingBudgets
import Theorems.RectangleTilingsTrimCollectorFront

/-! Reserve the two true recoding windows and their common collector
before choosing the physical event locations. -/

set_option autoImplicit false
set_option maxHeartbeats 1900000
noncomputable section

namespace ContinuousRectangleTilings

structure MachineRecodingTiming (M : ℕ+) (start : ℤ) (H middle collar center : ℕ) where
  left : EventInterval
  right : EventInterval
  left_lower : left.lower = start + (H : ℤ)
  left_width : left.width = collar
  right_lower : right.lower = left.upper + (center : ℤ)
  right_width : right.width = collar
  right_upper : right.upper = start + ((H + middle : ℕ) : ℤ)
  total : left.width + center + right.width = middle

theorem exists_uniform_machineRecodingTiming (M : ℕ+) (H minimum central collectorMinimum : ℕ)
    (hH : (M : ℕ) ∣ H) :
    ∃ middle collar center : ℕ,
      H ≤ middle ∧
      0 < collar ∧ (M : ℕ) ∣ collar ∧ 2 * (minimum + (M : ℕ)) + central ≤ collar ∧
      0 < center ∧ (M : ℕ) ∣ center ∧ collectorMinimum ≤ center ∧ (M : ℕ) ∣ middle ∧
      ∀ start : ℤ, Nonempty (MachineRecodingTiming M start H middle collar center) := by
  obtain ⟨hpos, hdiv, hneed⟩ := runRecodingCollarHeight_spec M minimum central
  let collar := max H (runRecodingCollarHeight M minimum central)
  let center := (collectorMinimum + 1) * (M : ℕ)
  let middle := collar + center + collar
  have hc : 0 < collar := hpos.trans_le (le_max_right _ _)
  have hPerC : (M : ℕ) ∣ collar := by
    unfold collar
    rw [max_def]
    split
    · exact hdiv
    · exact hH
  have hDepth : collectorMinimum + 1 ≤ center := Nat.le_mul_of_pos_right _ M.pos
  have hCenter : 0 < center := (Nat.zero_lt_succ _).trans_le hDepth
  have hPerCenter : (M : ℕ) ∣ center := dvd_mul_left _ _
  have hMid : H ≤ middle := (show H ≤ collar from le_max_left _ _).trans ((Nat.le_add_right collar center).trans (Nat.le_add_right _ collar))
  refine ⟨middle, collar, center, hMid, hc, hPerC, hneed.trans (le_max_right _ _), hCenter,
    hPerCenter, (Nat.le_add_right _ _).trans hDepth, dvd_add (dvd_add hPerC hPerCenter) hPerC, ?_⟩
  intro start
  let a := start + (H : ℤ)
  let b := a + (collar : ℤ)
  let c := b + (center : ℤ)
  let d := c + (collar : ℤ)
  have hab : a ≤ b := le_add_of_nonneg_right (Int.natCast_nonneg _)
  have hcd : c ≤ d := le_add_of_nonneg_right (Int.natCast_nonneg _)
  let L : EventInterval := ⟨a, b, hab⟩
  let R : EventInterval := ⟨c, d, hcd⟩
  have hL : L.width = collar := by
    apply Int.ofNat_inj.mp
    rw [L.width_cast]
    change a + (collar : ℤ) - a = (collar : ℤ)
    ring
  have hR : R.width = collar := by
    apply Int.ofNat_inj.mp
    rw [R.width_cast]
    change c + (collar : ℤ) - c = (collar : ℤ)
    ring
  exact ⟨⟨L, R, rfl, hL, rfl, hR, by dsimp [a, b, c, d, middle, R]; push_cast; ring,
    by rw [hL, hR]⟩⟩

namespace ScheduledDirectionalMovie

theorem collector_machineTime {ι : Type} [DecidableEq ι]
    {P : Finset (Box 4)} {A : HalfOpenLatticeBox 4} {I : Finset ι}
    {B : ι → HalfOpenLatticeBox 4} {movie : Fin 4} {M : ℕ+}
    {kind : ι → DirectionalHoleKind movie}
    {bottom top H middle gap countBound maxWidth expansion a K : ℕ}
    (S : ScheduledDirectionalMovie P A I B movie M kind bottom top (H + middle + H)
      gap countBound maxWidth expansion a K) :
    A.lower movie + ((S.leftHeight + 0 : ℕ) : ℤ) = S.time.lo ∧
      S.time.lo + ((((H + middle + H) + 0) : ℕ) : ℤ) = S.outsideStart := by
  exact ⟨S.leftHeight_end, rfl⟩

end ScheduledDirectionalMovie
end ContinuousRectangleTilings

