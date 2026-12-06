import Theorems.RectangleTilingsCapRunReadback

/-! Extending the base of a run wrapper with positive cap space keeps
its original normal endpoints available for the eventual restoration. -/

set_option autoImplicit false

noncomputable section

namespace ContinuousRectangleTilings

/-- The long axis can end at arbitrary normal phases. If its remaining
boundary gap would be too small, the outside reserve absorbs that gap
all the way to the ambient face. The transverse margins retain their
periodic length and exact original face contacts. -/
theorem exists_runCapCollarBox (ambient inner : HalfOpenLatticeBox 3) (normal : Fin 3)
    (M : ℕ+) (cutoff pad margin : ℕ) (hPad : cutoff ≤ pad)
    (hPadPeriod : (M : ℕ) ∣ pad) (hIn : inner.IsNestedIn ambient)
    (hIPer : ∀ j, (M : ℤ) ∣ inner.upper j - inner.lower j)
    (hLow : ∀ j,
      inner.lower j = ambient.lower j ∨
        ((if j = normal then cutoff else pad + margin : ℕ) : ℤ) ≤ inner.lower j - ambient.lower j)
    (hHigh : ∀ j,
      inner.upper j = ambient.upper j ∨
        ((if j = normal then cutoff else pad + margin : ℕ) : ℤ) ≤ ambient.upper j - inner.upper j) :
    ∃ outer : HalfOpenLatticeBox 3, inner.IsNestedIn outer ∧ outer.IsNestedIn ambient ∧
      (∀ j ≠ normal, (M : ℤ) ∣ outer.upper j - outer.lower j) ∧
      (∀ j, (inner.lower j - outer.lower j = 0 ∨ (cutoff : ℤ) ≤ inner.lower j - outer.lower j) ∧
        (outer.upper j - inner.upper j = 0 ∨ (cutoff : ℤ) ≤ outer.upper j - inner.upper j)) ∧
      (∀ j, (outer.lower j = ambient.lower j ∨ (pad : ℤ) ≤ inner.lower j - outer.lower j) ∧
        (outer.upper j = ambient.upper j ∨ (pad : ℤ) ≤ outer.upper j - inner.upper j)) ∧
      (∀ j, inner.lower j - outer.lower j ≤ ((pad + margin : ℕ) : ℤ) ∧
        outer.upper j - inner.upper j ≤ ((pad + margin : ℕ) : ℤ)) ∧
      (∀ j, (outer.lower j = ambient.lower j ∨ (margin : ℤ) ≤ outer.lower j - ambient.lower j) ∧
        (outer.upper j = ambient.upper j ∨ (margin : ℤ) ≤ ambient.upper j - outer.upper j)) := by
  let growLow (j : Fin 3) := if j = normal then
    if inner.lower j - ambient.lower j ≤ ((pad + margin : ℕ) : ℤ) then ambient.lower j
      else inner.lower j - (pad : ℤ)
    else if inner.lower j = ambient.lower j then inner.lower j else inner.lower j - (pad : ℤ)
  let growHigh (j : Fin 3) := if j = normal then
    if ambient.upper j - inner.upper j ≤ ((pad + margin : ℕ) : ℤ) then ambient.upper j
      else inner.upper j + (pad : ℤ)
    else if inner.upper j = ambient.upper j then inner.upper j else inner.upper j + (pad : ℤ)
  let outer : HalfOpenLatticeBox 3 := ⟨growLow, growHigh⟩
  have hPad' : (cutoff : ℤ) ≤ pad := Int.ofNat_le.mpr hPad
  have low (j : Fin 3) : ambient.lower j ≤ growLow j ∧ growLow j ≤ inner.lower j ∧
      (inner.lower j - growLow j = 0 ∨ (cutoff : ℤ) ≤ inner.lower j - growLow j) ∧
      (growLow j = ambient.lower j ∨ (pad : ℤ) ≤ inner.lower j - growLow j) ∧
      inner.lower j - growLow j ≤ ((pad + margin : ℕ) : ℤ) ∧
      (growLow j = ambient.lower j ∨ (margin : ℤ) ≤ growLow j - ambient.lower j) := by
    have hj := hIn j
    have h := hLow j
    dsimp only [growLow]
    split
    · rename_i hn
      rw [if_pos hn] at h
      split <;> omega
    · rename_i hn
      rw [if_neg hn] at h
      split <;> omega
  have high (j : Fin 3) : inner.upper j ≤ growHigh j ∧ growHigh j ≤ ambient.upper j ∧
      (growHigh j - inner.upper j = 0 ∨ (cutoff : ℤ) ≤ growHigh j - inner.upper j) ∧
      (growHigh j = ambient.upper j ∨ (pad : ℤ) ≤ growHigh j - inner.upper j) ∧
      growHigh j - inner.upper j ≤ ((pad + margin : ℕ) : ℤ) ∧
      (growHigh j = ambient.upper j ∨ (margin : ℤ) ≤ ambient.upper j - growHigh j) := by
    have hj := hIn j
    have h := hHigh j
    dsimp only [growHigh]
    split
    · rename_i hn
      rw [if_pos hn] at h
      split <;> omega
    · rename_i hn
      rw [if_neg hn] at h
      split <;> omega
  have hPD : (M : ℤ) ∣ (pad : ℤ) := by exact_mod_cast hPadPeriod
  refine ⟨outer, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro j
    exact ⟨(low j).2.1, (hIn j).2.1, (high j).1⟩
  · intro j
    exact ⟨(low j).1, (low j).2.1.trans ((hIn j).2.1.trans (high j).1), (high j).2.1⟩
  · intro j hj
    have hl : (M : ℤ) ∣ inner.lower j - growLow j := by
      dsimp only [growLow]
      rw [if_neg hj]
      split
      · rw [sub_self]
        exact dvd_zero _
      · rw [sub_sub_cancel]
        exact hPD
    have hu : (M : ℤ) ∣ growHigh j - inner.upper j := by
      dsimp only [growHigh]
      rw [if_neg hj]
      split
      · rw [sub_self]
        exact dvd_zero _
      · rw [add_sub_cancel_left]
        exact hPD
    change (M : ℤ) ∣ growHigh j - growLow j
    have he : growHigh j - growLow j = growHigh j - inner.upper j +
      (inner.upper j - inner.lower j) + (inner.lower j - growLow j) := by omega
    rw [he]
    exact dvd_add (dvd_add hu (hIPer j)) hl
  · exact fun j => ⟨(low j).2.2.1, (high j).2.2.1⟩
  · exact fun j => ⟨(low j).2.2.2.1, (high j).2.2.2.1⟩
  · exact fun j => ⟨(low j).2.2.2.2.1, (high j).2.2.2.2.1⟩
  · exact fun j => ⟨(low j).2.2.2.2.2, (high j).2.2.2.2.2⟩

/-- A nested port outside the extended reserve has the requested
separation from the actual inner wrapper in the same direction. -/
theorem HalfOpenLatticeBox.SeparatedBy.protected_runCapCollar {ambient inner outer Q : HalfOpenLatticeBox 3}
    {pad : ℤ} (hQ : Q.IsNestedIn ambient) (hPos : ∀ j, Q.lower j < Q.upper j)
    (hPad : ∀ j, (outer.lower j = ambient.lower j ∨ pad ≤ inner.lower j - outer.lower j) ∧
      (outer.upper j = ambient.upper j ∨ pad ≤ outer.upper j - inner.upper j))
    (hApart : Q.SeparatedBy outer 0) : Q.SeparatedBy inner pad := by
  obtain ⟨j, hj⟩ := hApart
  refine ⟨j, ?_⟩
  have hPos' := hPos j
  have hN := hQ j
  obtain ⟨hl, hu⟩ := hPad j
  rcases hj with h | h
  · left
    rcases hl with hl | hl <;> omega
  · right
    rcases hu with hu | hu <;> omega


theorem runCapCollar_width {ambient inner outer : HalfOpenLatticeBox 3} (pad : ℤ)
    (hRoom : ∀ j, pad ≤ ambient.upper j - ambient.lower j)
    (hNested : inner.IsNestedIn outer)
    (hPad : ∀ j, (outer.lower j = ambient.lower j ∨ pad ≤ inner.lower j - outer.lower j) ∧
      (outer.upper j = ambient.upper j ∨ pad ≤ outer.upper j - inner.upper j)) :
    ∀ j, pad ≤ outer.upper j - outer.lower j := by
  intro j
  have h := hNested j
  have hA := hRoom j
  obtain ⟨hl, hu⟩ := hPad j
  rcases hl with hl | hl <;> rcases hu with hu | hu <;> omega

end ContinuousRectangleTilings

