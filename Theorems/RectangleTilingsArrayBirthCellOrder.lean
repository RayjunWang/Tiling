import Theorems.RectangleTilingsPrefixArrayHistory
import Mathlib.Order.Interval.Finset.Fin

/-! Exact event-prefix readback from the actual chronological birth slots. -/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings.ProjectedArray

open scoped Classical

def arrayBirthsBefore {n m : ℕ} (slot : Fin n ↪o Fin m) (k : ℕ) : Finset (Fin n) :=
  Finset.univ.filter fun e => (slot e).val < k

def arrayBirthsDone {n m : ℕ} (slot : Fin n ↪o Fin m) (k : ℕ) : ℕ := (arrayBirthsBefore slot k).card

theorem arrayBirthsDone_zero {n m : ℕ} (slot : Fin n ↪o Fin m) : arrayBirthsDone slot 0 = 0 := by
  simp [arrayBirthsDone, arrayBirthsBefore]

theorem arrayBirthsDone_final {n m : ℕ} (slot : Fin n ↪o Fin m) : arrayBirthsDone slot m = n := by
  have h : arrayBirthsBefore slot m = Finset.univ := by
    ext e
    simp [arrayBirthsBefore]
  simp [arrayBirthsDone, h]

theorem arrayBirthsBefore_eq_prefix {n m : ℕ} (slot : Fin n ↪o Fin m) (k : ℕ) :
    arrayBirthsBefore slot k = arrayBirthPrefix n (arrayBirthsDone slot k) := by
  ext e
  simp only [arrayBirthsBefore, arrayBirthPrefix, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro he
    have hSub : Finset.Iic e ⊆ arrayBirthsBefore slot k := by
      intro f hf
      have hh : (slot f).val ≤ (slot e).val := slot.monotone (Finset.mem_Iic.mp hf)
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hh.trans_lt he⟩
    have hc := Finset.card_le_card hSub
    rw [Fin.card_Iic] at hc
    change e.val < (arrayBirthsBefore slot k).card
    omega
  · intro he
    by_contra hn
    have hk : k ≤ (slot e).val := by omega
    have hSub : arrayBirthsBefore slot k ⊆ Finset.Iio e := by
      intro f hf
      have hf := (Finset.mem_filter.mp hf).2
      apply Finset.mem_Iio.mpr
      have hat : (slot f).val < (slot e).val := lt_of_lt_of_le hf hk
      exact slot.lt_iff_lt.mp hat
    have hc := Finset.card_le_card hSub
    rw [Fin.card_Iio] at hc
    change e.val < (arrayBirthsBefore slot k).card at he
    omega

theorem arrayBirthsDone_at {n m : ℕ} (slot : Fin n ↪o Fin m) (e : Fin n) :
    arrayBirthsDone slot (slot e).val = e.val := by
  have h : arrayBirthsBefore slot (slot e).val = Finset.Iio e := by
    ext f
    simp only [arrayBirthsBefore, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Iio]
    exact slot.lt_iff_lt
  rw [arrayBirthsDone, h, Fin.card_Iio]

theorem arrayBirthsDone_after {n m : ℕ} (slot : Fin n ↪o Fin m) (e : Fin n) :
    arrayBirthsDone slot ((slot e).val + 1) = e.val + 1 := by
  have h : arrayBirthsBefore slot ((slot e).val + 1) = Finset.Iic e := by
    ext f
    simp only [arrayBirthsBefore, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Iic,
      Nat.lt_succ_iff]
    exact slot.le_iff_le
  rw [arrayBirthsDone, h, Fin.card_Iic]

theorem arrayBirthsDone_wait {n m : ℕ} (slot : Fin n ↪o Fin m) (k : ℕ)
    (hNone : ∀ e, (slot e).val ≠ k) : arrayBirthsDone slot (k + 1) = arrayBirthsDone slot k := by
  unfold arrayBirthsDone
  congr 1
  ext e
  simp only [arrayBirthsBefore, Finset.mem_filter, Finset.mem_univ, true_and]
  have he := hNone e
  omega

/-- The abstract prefix inventory is exactly the set of event arrays
already born slot the actual chronology cut. -/
theorem PrefixArrayHistory.carriers_at_cut {P : Finset (Box 4)} {movie : Fin 4} {scale n m : ℕ}
    {initial : ArrayBoundary P movie scale} {born : Fin n → ArrayBoundary P movie scale}
    (H : PrefixArrayHistory initial born) (slot : Fin n ↪o Fin m) (k : ℕ) :
    (H.state (arrayBirthsDone slot k)).carriers = initial.carriers ∪
      (arrayBirthsBefore slot k).biUnion (fun e => (born e).carriers) := by
  rw [H.carriers, ← arrayBirthsBefore_eq_prefix]

theorem PrefixArrayHistory.support_at_cut {P : Finset (Box 4)} {movie : Fin 4} {scale n m : ℕ}
    {initial : ArrayBoundary P movie scale} {born : Fin n → ArrayBoundary P movie scale}
    (H : PrefixArrayHistory initial born) (slot : Fin n ↪o Fin m) (k : ℕ) :
    (H.state (arrayBirthsDone slot k)).footprintSupport = initial.footprintSupport ∪
      (arrayBirthsBefore slot k).biUnion (fun e => (born e).footprintSupport) := by
  rw [H.support, ← arrayBirthsBefore_eq_prefix]

end ContinuousRectangleTilings.ProjectedArray
