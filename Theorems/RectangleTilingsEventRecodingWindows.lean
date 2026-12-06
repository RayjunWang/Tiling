import Theorems.RectangleTilingsMovieEventRecodingSchedule
import Theorems.RectangleTilingsScheduledRunReserves

/-! Exact collars adjacent to each physical event cut. -/

set_option autoImplicit false

namespace ContinuousRectangleTilings.EventInterval

def recodingWindow (B : EventInterval) (forward : Bool) (height : ℕ) : EventInterval :=
  if forward then ⟨B.upper, B.upper + (height : ℤ), by omega⟩
  else ⟨B.lower - (height : ℤ), B.lower, by omega⟩

theorem recodingWindow_width (B : EventInterval) (forward : Bool) (height : ℕ) :
    (B.recodingWindow forward height).width = height := by
  apply Int.ofNat_inj.mp
  rw [(B.recodingWindow forward height).width_cast]
  cases forward <;> simp [recodingWindow]

theorem recodingWindows_ordered {B C : EventInterval} (forward backward : Bool) (height : ℕ)
    (h : B.upper + 2 * (height : ℤ) < C.lower) :
    (B.recodingWindow forward height).upper < (C.recodingWindow backward height).lower := by
  have hb := B.ordered
  have hc := C.ordered
  cases forward <;> cases backward <;> simp only [recodingWindow, Bool.false_eq_true, if_false, if_true] <;> omega

theorem recodingWindow_avoids_laterBand {B C : EventInterval} (forward : Bool) (height : ℕ)
    (h : B.upper + 2 * (height : ℤ) < C.lower) :
    (B.recodingWindow forward height).upper < C.lower := by
  have hb := B.ordered
  cases forward <;> simp only [recodingWindow, Bool.false_eq_true, if_false, if_true] <;> omega

theorem laterRecodingWindow_avoids_band {B C : EventInterval} (forward : Bool) (height : ℕ)
    (h : B.upper + 2 * (height : ℤ) < C.lower) :
    B.upper < (C.recodingWindow forward height).lower := by
  have hc := C.ordered
  cases forward <;> simp only [recodingWindow, Bool.false_eq_true, if_false, if_true] <;> omega

theorem recodingWindow_phase (B : EventInterval) (forward : Bool) (height M : ℕ) (start : ℤ)
    (hH : M ∣ height) (hLow : B.lower ≡ start [ZMOD (M : ℤ)])
    (hUp : B.upper ≡ start [ZMOD (M : ℤ)]) :
    (B.recodingWindow forward height).lower ≡ start [ZMOD (M : ℤ)] ∧
      (B.recodingWindow forward height).upper ≡ start [ZMOD (M : ℤ)] := by
  have hDiv : (M : ℤ) ∣ (height : ℤ) := by exact_mod_cast hH
  have hp := Int.modEq_zero_iff_dvd.mpr hDiv
  cases forward
  · refine ⟨?_, hLow⟩
    simpa only [recodingWindow, Bool.false_eq_true, if_false, sub_zero] using hLow.sub hp
  · refine ⟨hUp, ?_⟩
    simpa only [recodingWindow, if_true, add_zero] using hUp.add hp

theorem recodingWindow_inside {B : EventInterval} (forward : Bool) (height : ℕ) (start finish : ℤ)
    (hB : start ≤ B.lower ∧ B.upper ≤ finish)
    (hRoom : if forward then B.upper + (height : ℤ) ≤ finish else start ≤ B.lower - (height : ℤ)) :
    start ≤ (B.recodingWindow forward height).lower ∧ (B.recodingWindow forward height).upper ≤ finish := by
  have h := B.ordered
  cases forward <;>
    simp only [recodingWindow, Bool.false_eq_true, if_false, if_true] at hRoom ⊢ <;> omega

end ContinuousRectangleTilings.EventInterval
