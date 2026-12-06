import Theorems.RectangleTilingsOnlineMovieAssembly

/-! Restrict the actual complete chronology to the two sides of its
collector. Every other literal event or recoder remains a whole cell. -/

set_option autoImplicit false
set_option maxHeartbeats 2300000

namespace ContinuousRectangleTilings.LiteralMovieChronology

variable {M : ℕ+} {start finish : ℤ}
  (C : LiteralMovieChronology start finish M)

theorem exists_chronologies_around_cell (k : ℕ) (hk : k < C.count) :
    ∃ L : LiteralMovieChronology start (C.cell k).lower M,
    ∃ R : LiteralMovieChronology (C.cell k).upper finish M,
      L.count = k ∧ R.count = C.count - (k + 1) ∧
      (∀ j < L.count, L.cell j = C.cell j) ∧
      (∀ j < R.count, R.cell j = C.cell (k + 1 + j)) ∧
      (∀ j < C.count, j ≠ k →
        (∃ q < L.count, L.cell q = C.cell j) ∨ (∃ q < R.count, R.cell q = C.cell j)) := by
  let left := C.subChronology 0 k (Nat.zero_le _) hk.le
  let right := C.subChronology (k + 1) C.count hk le_rfl
  have hLeft : ∃ L : LiteralMovieChronology (C.cut 0) (C.cut k) M,
      L.count = k ∧ ∀ j < L.count, L.cell j = C.cell j := by
    refine ⟨left, Nat.sub_zero k, ?_⟩
    intro j hj
    have h := C.subChronology_cell 0 k (Nat.zero_le _) hk.le j hj
    simpa only [Nat.zero_add] using h
  have hRight : ∃ R : LiteralMovieChronology (C.cut (k + 1)) (C.cut C.count) M,
      R.count = C.count - (k + 1) ∧ ∀ j < R.count, R.cell j = C.cell (k + 1 + j) :=
    ⟨right, rfl, fun j hj => C.subChronology_cell (k + 1) C.count hk le_rfl j hj⟩
  rw [C.origin, ← C.cell_lower hk] at hLeft
  rw [C.final, ← C.cell_upper hk] at hRight
  obtain ⟨L, hcL, hL⟩ := hLeft
  obtain ⟨R, hcR, hR⟩ := hRight
  refine ⟨L, R, hcL, hcR, hL, hR, ?_⟩
  intro j hj hne
  rcases lt_or_gt_of_ne hne with h | h
  · have hq : j < L.count := hcL.symm ▸ h
    exact Or.inl ⟨j, hq, hL j hq⟩
  · have hdiff : j - (k + 1) < R.count := by rw [hcR]; omega
    have hRead := hR (j - (k + 1)) hdiff
    rw [Nat.add_sub_of_le h] at hRead
    exact Or.inr ⟨j - (k + 1), hdiff, hRead⟩

end ContinuousRectangleTilings.LiteralMovieChronology

