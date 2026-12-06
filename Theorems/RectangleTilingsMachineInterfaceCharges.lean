import Theorems.RectangleTilingsFixedOutsideArrayMachine
import Theorems.RectangleTilingsDelayedArrayChargeJoin

/-! The untouched machine room and the two exact array interfaces have
zero full charge, including when a periodic delay separates the stages. -/

set_option autoImplicit false
set_option maxHeartbeats 550000

namespace ContinuousRectangleTilings.ProjectedArray

theorem periodicMachineRoom_charge_zero {P : Finset (Box 4)} (hP : TwoAxisCondition P)
    (M : ℕ+) (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ))
    (movie : Fin 4) (room : HalfOpenLatticeBox 3) (start : ℤ) (height : ℕ)
    (ho : ∀ j, room.lower j ≤ room.upper j)
    (hp : ∀ j, (M : ℤ) ∣ room.upper j - room.lower j) (hh : (M : ℕ) ∣ height) :
    finiteRegionCharge P (extrudedRegion movie start height room.finsetCells) = 0 := by
  obtain ⟨T, hT, _, _⟩ := hP 0 1 (by decide) 2 2 Nat.prime_two Nat.prime_two
  rw [extrudedRegion_box]
  apply finiteRegionCharge_eq_zero_of_multipleGrid _ ⟨T, hT⟩ (extrudedBox_ordered _ _ _ _ ho)
  intro j
  have hd := Int.natCast_dvd_natCast.mpr (hM T hT j)
  apply hd.trans
  by_cases hj : j = movie
  · subst j
    simpa only [extrudedBox_normal_lower, extrudedBox_normal_upper, add_sub_cancel_left] using
      Int.natCast_dvd_natCast.mpr hh
  · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hj
    simpa only [extrudedBox_transverse_lower, extrudedBox_transverse_upper] using hp k

theorem FixedOutsideArrayMachine.interface_charges_zero
    {P : Finset (Box 4)} {M : ℕ+} {movie : Fin 4} {scale : ℕ}
    {room : HalfOpenLatticeBox 3} {A B : ArrayBoundary P movie scale}
    {start : ℤ} {H upper exportBound : ℕ}
    (X : FixedOutsideArrayMachine P M movie scale room A B start H upper exportBound)
    (before beforeWait afterWait : ℕ) (outerStart after : ℤ)
    (hM : ∀ R ∈ P, (R movie : ℕ) ∣ (M : ℕ))
    (hb : (M : ℕ) ∣ before) (hm : (M : ℕ) ∣ H)
    (hw₁ : (M : ℕ) ∣ beforeWait) (hw₂ : (M : ℕ) ∣ afterWait)
    (hAt : outerStart + ((before + beforeWait : ℕ) : ℤ) = start)
    (hFit : ∀ p ∈ A.carriers, A.height p ≤ before)
    (hRight : start + (((H + H + H) + afterWait : ℕ) : ℤ) = after) :
    (finiteRegionCharge P (A.above outerStart before) +
      finiteRegionCharge P (X.input.below start) = 0) ∧
    (finiteRegionCharge P (X.output.above start (H + H + H)) +
      finiteRegionCharge P (B.below after) = 0) := by
  constructor
  · have h := X.input_join.join_charge_across_periodic_wait outerStart hM hb hw₁ hFit
    rw [hAt] at h
    exact h
  · have h := X.output_join.join_charge_across_periodic_wait start hM
      (dvd_add (dvd_add hm hm) hm) hw₂ (fun p hp => (X.positive.outputFits p hp).1)
    rw [hRight] at h
    exact h

end ContinuousRectangleTilings.ProjectedArray
