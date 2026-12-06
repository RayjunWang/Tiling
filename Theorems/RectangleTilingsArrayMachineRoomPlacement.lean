import Theorems.RectangleTilingsFreePeriodicInterval
import Theorems.RectangleTilingsUniformArrayTrackBudget

/-! Choose an actual periodic array room clear of every stationary obstacle. -/

set_option autoImplicit false
set_option maxHeartbeats 2250000
noncomputable section

namespace ContinuousRectangleTilings

/-- A finite family may have arbitrarily long normal supports. One
short coordinate per obstacle suffices to place a periodic room with
any prescribed width and clearance. -/
theorem exists_periodicRoom_avoiding_shortSides {d : ℕ} {ι : Type*}
    (A : HalfOpenLatticeBox d) (I : Finset ι) (O : ι → HalfOpenLatticeBox d)
    (M : ℕ+) (length : Fin d → ℕ) (bound margin gap : ℕ)
    (hLength : ∀ j, 0 < length j ∧ (M : ℕ) ∣ length j)
    (hOrder : ∀ p ∈ I, ∀ j, (O p).lower j ≤ (O p).upper j)
    (hShort : ∀ p ∈ I, ∃ j, (O p).upper j - (O p).lower j ≤ (bound : ℤ))
    (hWide : ∀ j, ((((I.card + 1) * ((length j + bound + 2 * gap + 1) * (M : ℕ)) : ℕ)) : ℤ)
      + 2 * (margin : ℤ) ≤ A.upper j - A.lower j) :
    ∃ R : HalfOpenLatticeBox d,
      (∀ j, A.lower j + (margin : ℤ) ≤ R.lower j ∧ R.upper j + (margin : ℤ) ≤ A.upper j) ∧
      (∀ j, R.upper j - R.lower j = (length j : ℤ)) ∧
      (∀ j, R.lower j ≡ A.lower j + (margin : ℤ) [ZMOD (M : ℤ)]) ∧
      (∀ p ∈ I, R.SeparatedBy (O p) (gap : ℤ)) := by
  classical
  let keep (j : Fin d) := I.filter (fun p => (O p).upper j - (O p).lower j ≤ (bound : ℤ))
  let bar (j : Fin d) (p : ι) : EventInterval :=
    if hp : p ∈ I then ⟨(O p).lower j, (O p).upper j, hOrder p hp j⟩ else EventInterval.point 0
  have read (j : Fin d) (p : ι) (hp : p ∈ keep j) :
      (bar j p).lower = (O p).lower j ∧ (bar j p).upper = (O p).upper j := by
    have hm := (Finset.mem_filter.mp hp).1
    simp [bar, hm]
  have line (j : Fin d) :=
    exists_freePeriodicMovieInterval M (keep j) (bar j) (A.lower j + (margin : ℤ))
      (A.upper j - (margin : ℤ)) (length j) bound gap
      (hLength j).2
      (fun p hp => by
        apply Int.ofNat_le.mp
        rw [(bar j p).width_cast, (read j p hp).1, (read j p hp).2]
        exact (Finset.mem_filter.mp hp).2)
      (by
        let pitch := (length j + bound + 2 * gap + 1) * (M : ℕ)
        have hCard : (keep j).card ≤ I.card := Finset.card_filter_le _ _
        have hn : ((keep j).card + 1) * pitch ≤ (I.card + 1) * pitch :=
          Nat.mul_le_mul_right _ (Nat.succ_le_succ hCard)
        have hN := Int.ofNat_le.mpr hn
        have hW := hWide j
        change (((I.card + 1) * pitch : ℕ) : ℤ) + 2 * (margin : ℤ) ≤ A.upper j - A.lower j at hW
        change ((((keep j).card + 1) * pitch : ℕ) : ℤ) ≤ _ 
        omega)
  choose lo hLo hUp hPhase _ hClear using line
  let R : HalfOpenLatticeBox d := ⟨lo, fun j => lo j + (length j : ℤ)⟩
  refine ⟨R, fun j => ⟨hLo j, by have := hUp j; change lo j + (length j : ℤ) + (margin : ℤ) ≤ _; omega⟩,
    fun j => add_sub_cancel_left _ _, hPhase, ?_⟩
  intro p hp
  obtain ⟨j, hj⟩ := hShort p hp
  have hm : p ∈ keep j := Finset.mem_filter.mpr ⟨hp, hj⟩
  exact ⟨j, by simpa only [(read j p hm).1, (read j p hm).2] using hClear j p hm⟩

end ContinuousRectangleTilings

